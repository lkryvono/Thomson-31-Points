# Certificates

The computational part of the proof consists of statements that Lean's kernel proves by evaluating a checker on stored
data. The checkers and the theorems that derive a mathematical statement from an accepted check are in
[LeanCode](../LeanCode). The data are 37,717 further modules of the library `T31` and 100,871 files with
natural numbers, which these modules read. With 177 GB they are too large for the repository. They are stored in
47 compressed archives with 28.2 GB together, the files of the release `certificates` of this repository.
This folder holds the SHA-256 of all archives and the program that fetches, checks and unpacks them.

| Part | Contents | Modules | Number files | Archives | MB | Main theorems |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `Stars` | Lower bounds for the energy terms at the stars. The tables contain, for every certificate, all pairs of neighbouring faces at a vertex. With them follow the prices of the stars and the exclusion of all but 71 classes | 5,097 | 4,288 | 13 | 6,751 | `G16.Bridge.mainGeometry`, `G16.Bridge.geometry`, `G16.Bridge.readyRoll` |
| `Faces` | Three tables of lower bounds for the energy terms of a face, checked for all side lengths in 15 × 15 × 15 boxes | 7,334 | 1,665 | 1 | 162 | `G16.ProdA.delivered`, `G16.ProdB.delivered`, `G16.ProdC.delivered` |
| `Search` | The search over the triangulations in the 71 classes: the stored prices (`Economy`, `LinkD…`, `BillD…`), the states of the search (`JobQ`, `Groups`, `Segments`, `Wheels`, `Axles`, `Verdict`), and the results for the classes (`Final`, `Pilot`) | 20,479 | 86,007 | 29 | 18,930 | `T31.Solve.Prepaid.allFaces`, `G16.Bridge.Check.universal`, `G16.Bridge.Check.dismissed`, `T31.Solve.Sealed71.component` |
| `Triangulations` | The triangulations at the end of the search: bounds that exclude all but 835 of them, and for each of the 835 the boxes of edge lengths that cover all possible edge lengths | 1,502 | 0 | 1 | 12 | `T31.Exit6.end_order`, `T31.NetPaid.routes8` |
| `Boxes` | The 2,903 boxes of edge lengths (`Box`), and the tables of lower bounds for the functions of a face that all boxes use (`GeoLib`, `GeoJoin`, `UniPage`) | 3,231 | 8,867 | 2 | 2,385 | `T31.Settlement8.paid` |
| `Other` | Tables that several parts use, and the numbers that belong to modules of [LeanCode/T31](../LeanCode/T31) | 74 | 44 | 1 | 9 |  |

The words *star*, *class*, *price* and *box* are explained in
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The sixth column gives the size
of the archives; the largest archive is `Boxes-01.tar.xz` with 1,539 MB.

## Modules and number files

The archives contain two kinds of files.

* Lean modules (`.lean`). They are the modules `T31.Certificates.<Family>.<Name>` of the library `T31`.
* Number files (all other files). Each of them belongs to one module, lies next to it, and has the name of the module.
  The module reads it with a command of [LeanCode/T31Reader.lean](../LeanCode/T31Reader.lean), for example
  `readBook16 "Box….bin"`. The command adds definitions whose values are the natural numbers of the file. They become
  part of the compiled module, and the kernel evaluates the checkers on them.

Nobody has to trust a number file: the kernel evaluates the checks on the numbers that were read, and a wrong number can only
make a check fail. Then the module does not compile. All
modules and number files were written by programs. The programs are not part of this repository, and the proof does not
depend on them.

Lake does not know that a module reads a number file. If you change a number file by hand, change its module too or
remove the compiled files, so that Lake compiles the module again.

## Unpacking

From the root of the repository:

```sh
python3 Certificates/unpack.py
```

The program looks for the archives in the folder `Certificates/archives`. It downloads those that are not there with the
GitHub command line program (`gh release download certificates`, after `gh auth login`). Without `gh`, download the files
of the release in a browser and put them into this folder. Before the program unpacks anything, it compares every archive
with [ARCHIVES.sha256](ARCHIVES.sha256), and it stops if one is missing or differs. It needs Python 3.8 or later with
xz support.

```sh
python3 Certificates/unpack.py --from DIR   # the archives lie in the folder DIR
python3 Certificates/unpack.py --check      # compare every unpacked file with the archives, byte for byte
python3 Certificates/unpack.py --clean      # remove the unpacked files again
```

On Linux the archives can also be checked with `sha256sum -c ../ARCHIVES.sha256` in the folder `Certificates/archives`.
The file [.gitignore](../.gitignore) keeps the unpacked files out of the repository. After the unpacking and the check the
archives are not needed any more.
