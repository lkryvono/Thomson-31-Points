#!/usr/bin/env python3
"""Get the archives of the certificates, check them, and unpack them into the library.

    python3 Certificates/unpack.py                  everything: download, digests, unpacking
    python3 Certificates/unpack.py --from FOLDER    the same with archives that lie in FOLDER
    python3 Certificates/unpack.py --check          compare every unpacked file with the archives, byte for byte
    python3 Certificates/unpack.py --clean          remove the unpacked files again (the archives stay)

The archives are the files of the release `certificates` of this repository. The program looks for them in the
folder `Certificates/archives` (or in FOLDER). Archives that are not there are downloaded into this folder by the
GitHub command line program: `gh release download certificates`. Without `gh`, download the files of the release
in a browser and put them into this folder.

`ARCHIVES.sha256` lists the SHA-256 of every archive in the format of `sha256sum`. The program compares all
archives with this list BEFORE it unpacks anything, and it stops if an archive is missing or differs. The archives
contain Lean modules (`.lean`), which go to `LeanCode/T31/Certificates`, and the numbers that Lean modules read
(all other files), each of which goes to the folder of its module in `LeanCode/T31`.

The program needs Python 3.8 or later with its standard library, including the module `lzma`. The option `--jobs N`
sets the number of processes (default: all cores).
"""
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
TARGET = os.path.join(os.path.dirname(HERE), "LeanCode", "T31")
LIST = os.path.join(HERE, "ARCHIVES.sha256")
RELEASE = "certificates"
NAME = re.compile(r"(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+){1,2}")


def archives():
    with open(LIST, encoding="utf-8") as lines:
        return {name: digest for digest, name in (line.rstrip("\n").split("  ", 1) for line in lines if line.strip())}


def download(names, folder, repo):
    """Download the missing archives of the release with `gh`."""
    if shutil.which("gh") is None:
        return "the program `gh` was not found"
    os.makedirs(folder, exist_ok=True)
    command = ["gh", "release", "download", RELEASE, "--dir", folder, "--skip-existing"]
    if repo:
        command += ["--repo", repo]
    for name in names:
        command += ["--pattern", name]
    print(f"downloading {len(names)} archives of the release `{RELEASE}` into {folder}", flush=True)
    done = subprocess.run(command, cwd=HERE)
    return None if done.returncode == 0 else f"`gh release download {RELEASE}` ended with exit code {done.returncode}"


def digest(job):
    path, expected = job
    if not os.path.exists(path):
        return path, "MISSING"
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return path, "ok" if h.hexdigest() == expected else "MISMATCH"


def entries(path):
    """The files of an archive: position below LeanCode/T31, contents."""
    with tarfile.open(path, "r|xz") as archive:
        for member in archive:
            if not (member.isfile() and NAME.fullmatch(member.name)):
                raise ValueError(f"unexpected entry {member.name!r} in {path}")
            if member.name.endswith(".lean") and not member.name.startswith("Certificates/"):
                raise ValueError(f"module outside of LeanCode/T31/Certificates: {member.name!r} in {path}")
            yield os.path.join(TARGET, *member.name.split("/")), archive.extractfile(member).read()


def same(target, data):
    if not os.path.isfile(target) or os.path.getsize(target) != len(data):
        return False
    with open(target, "rb") as f:
        return f.read() == data


def unpack(path):
    """Write the files of an archive. A file that is already there with the same contents stays as it is."""
    written = kept = size = 0
    for target, data in entries(path):
        size += len(data)
        if same(target, data):
            kept += 1
            continue
        os.makedirs(os.path.dirname(target), exist_ok=True)
        with open(target + ".part", "wb") as f:
            f.write(data)
        os.replace(target + ".part", target)
        written += 1
    return path, written, kept, size


def check(path):
    return path, [target for target, data in entries(path) if not same(target, data)], None, None


def remove(path):
    n = 0
    for target, _ in entries(path):
        if os.path.exists(target):
            os.remove(target)
            n += 1
    return path, n, None, None


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--from", dest="folder", default=os.path.join(HERE, "archives"),
                        help="folder of the archives (default: Certificates/archives)")
    parser.add_argument("--repo", help="repository of the release as OWNER/NAME (default: the origin of this clone)")
    parser.add_argument("--check", action="store_true", help="compare the unpacked files with the archives")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked files")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="number of processes")
    args = parser.parse_args()
    folder = os.path.abspath(args.folder)
    listed = archives()
    missing = [name for name in listed if not os.path.exists(os.path.join(folder, name))]
    trouble = download(missing, folder, args.repo) if missing else None
    with ProcessPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        wrong = [(path, state) for path, state in
                 pool.map(digest, [(os.path.join(folder, name), h) for name, h in listed.items()]) if state != "ok"]
        if wrong:
            if trouble:
                print(trouble, file=sys.stderr)
            for path, state in wrong[:20]:
                print(f"  {state}: {os.path.basename(path)}", file=sys.stderr)
            print(f"STOPPED, nothing was changed: {len(wrong)} of the {len(listed)} archives in {folder} are missing or "
                  f"differ from Certificates/ARCHIVES.sha256. They are the files of the release `{RELEASE}` of this "
                  "repository.", file=sys.stderr)
            return 1
        print(f"archives: {len(listed)}, all with the digest of ARCHIVES.sha256", flush=True)
        paths = sorted((os.path.join(folder, name) for name in listed), key=lambda p: (-os.path.getsize(p), p))
        job = check if args.check else remove if args.clean else unpack
        total = [0, 0, 0]
        bad = []
        for path, a, b, c in pool.map(job, paths):
            if args.check:
                bad += a
                print(f"  {os.path.basename(path)}: {len(a)} files differ", flush=True)
            elif args.clean:
                total[0] += a
            else:
                total = [total[0] + a, total[1] + b, total[2] + c]
                print(f"  {os.path.basename(path)}: {a + b} files", flush=True)
    if args.check:
        for target in bad[:20]:
            print(f"  missing or different: {os.path.relpath(target, os.path.dirname(HERE))}", file=sys.stderr)
        print("all files agree with the archives" if not bad else f"FAILED: {len(bad)} files are missing or differ")
        return 1 if bad else 0
    print(f"removed {total[0]} files" if args.clean else
          f"unpacked {total[0]} files, {total[1]} were there already, {total[2] / 1e9:.1f} GB in all")
    return 0


if __name__ == "__main__":
    sys.exit(main())
