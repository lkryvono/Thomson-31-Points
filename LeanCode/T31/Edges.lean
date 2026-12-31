module
public import T31.Fast

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
noncomputable def lane (x i : Nat) := atN x 64 i
noncomputable def mask12 : Nat := Nat.pred (Nat.shiftLeft 1 768) /! Nat.pred (Nat.shiftLeft 1 64)
noncomputable def bit12 : Nat := Nat.shiftLeft mask12 63
noncomputable def good12 (x : Nat) := Nat.land x (mask12 *! 18374686479671623680) =! 0
noncomputable def within (x y : Nat) := Nat.land (x +! bit12 -! y) bit12 =! bit12
noncomputable def splitPos (x k : Nat) := Nat.shiftLeft (x -! U) k
noncomputable def splitNeg (x k : Nat) := Nat.shiftLeft (U -! x) (k +! 104)
noncomputable def mkJ (x : Nat) :=
  Nat.shiftLeft 1 1144 +! at56 x 0 +! splitPos (at56 x 2) 104 +! splitPos (at56 x 1) 312 +!
    splitPos (at56 x 3) 520 +! splitPos (at56 x 4) 728 +! splitPos (at56 x 5) 936 -!
    (U +! splitNeg (at56 x 2) 104 +! splitNeg (at56 x 1) 312 +! splitNeg (at56 x 3) 520 +!
     splitNeg (at56 x 4) 728 +! splitNeg (at56 x 5) 936)
noncomputable def gPack (x : Nat) :=
  Nat.shiftLeft 1 1040 +! lane x 5 +! splitPos (lane x 0) 104 +! Nat.shiftLeft (lane x 1) 312 +!
    splitPos (lane x 2) 416 +! splitPos (lane x 3) 624 +! splitPos (lane x 4) 832 -!
    (U +! splitNeg (lane x 0) 104 +! Nat.shiftLeft U 312 +! splitNeg (lane x 2) 416 +!
     splitNeg (lane x 3) 624 +! splitNeg (lane x 4) 832)
noncomputable def jvec (p : CP) (i : Nat) := bif i =! 0 then p.j0 else bif i =! 1 then p.j1 else p.j2
noncomputable def geometry (d : Data) (i : Nat) := bif i =! d.k -! 1 then 106230000000 else at40 d.kn i
noncomputable def knots (d : Data) :=
  (2 ≤! d.k && d.k ≤! 32) && (at40 d.kn 0 =! 51900000000) &&
  (106230000000 ≤! at40 d.kn (d.k -! 1)) && every (fun i => 128 +! geometry d i ≤! geometry d (i +! 1)) (d.k -! 1)
noncomputable def commonSlabs (d : Data) (f i : Nat) (p : TP) (cp : CP) (ep : EP) (mesh span : Nat → Nat) :=
  bindN (dir d f i) fun dr => bindN (dr /! 2) fun e => bindN (coeff d dr) fun c =>
  bindN (atN p.roots 24 i) fun root =>
  (atN root 12 0 ≤! atN root 12 1) && (atN root 12 1 ≤! 128 *! (d.k -! 1)) &&
  (at40 (mesh (atN root 12 0)) 0 ≤! lo d e) && (hi d e ≤! at40 (mesh (atN root 12 1)) 0) &&
  every (fun l => bindN (i *! (d.k -! 1) +! l) fun u =>
    bindN (atN ep.ss 768 u) fun s => good12 s &&
    slab d dr c l (span l) (geometry d (l +! 1)) s &&
    (l =! 0 || bindN (atN ep.js 336 u) fun j =>
      (mkJ j =! atN (jvec cp i) 1248 l) && spike d dr l (mesh (128 *! l)) j)) (d.k -! 1)
noncomputable def checkNode (d : Data) (f : Nat) (v : VP) (mesh : Nat → Nat) (i : Nat) :=
  bindN (atN v.nc 352 i) fun w => bindN (atN w 12 0) fun x => bindN (atN w 2 6) fun a =>
  (a ≤! 2 && x ≤! 128 *! (d.k -! 1)) &&
  bindN (dir d f a) fun dr => bindN (coeff d dr) fun c =>
  node d dr c ((x -! 1) /! 128) (mesh x) (Nat.shiftRight w 16)
noncomputable def validW (d : Data) (e l r a b : Nat) :=
  bindN (at40 d.kn l) fun p => bindN (at40 d.kn (l +! 1)) fun q =>
  bindN (e *! d.k +! l) fun i =>
  bindN (at40 d.w i *! (q -! r) +! at40 d.w (i +! 1) *! (r -! p)) fun w =>
    2 *! a *! (q -! p) ≤! w && w ≤! 2 *! b *! (q -! p)
noncomputable def projFields (r h x t a b : Nat) :=
  (at56 t 0 +! lane x 6 =! 2 *! U) && (at56 t 1 =! lane x 7) && (at56 t 2 +! lane x 8 =! 2 *! U) &&
  (at56 t 3 =! lane x 9) && (at56 t 4 +! lane x 10 =! 2 *! U) && (at56 t 5 +! lane x 11 =! 2 *! U) &&
  (at56 t 6 *! unit ≤! U *! unit +! r *! a) && (U *! unit +! h *! b ≤! at56 t 7 *! unit) &&
  (Nat.shiftRight t 448 =! gPack x)
noncomputable def checkProj (d : Data) (f : Nat) (cp : CP) (ep : EP) (mesh : Nat → Nat) (u : Nat) :=
  bindN (atN cp.ss 1544 u) fun p => bindN (atN p 12 0) fun x => bindN (atN p 12 1) fun y =>
  bindN (atN p 2 12) fun i =>
  (i ≤! 2 && Nat.blt x y && y ≤! 128 *! (d.k -! 1)) &&
  bindN (at40 (mesh x) 0) fun r => bindN (at40 (mesh y) 0) fun h =>
  bindN (atN ep.vs 880 u) fun w => bindN (atN w 768 0) fun s => good12 s &&
  bindN (Nat.shiftRight w 768) fun z => bindN (at56 z 0 -! U) fun a => bindN (at56 z 1 -! U) fun b =>
  projFields r h s (Nat.shiftRight p 48) a b &&
  bindN (x /! 128) fun l => bindN ((y -! 1) /! 128) fun m =>
  bindN (dir d f i /! 2) fun e => validW d e l r a b && validW d e m h a b &&
  every (fun j => bindN (l +! j) fun k =>
    within s (atN ep.ss 768 (i *! (d.k -! 1) +! k)) &&
    (j =! 0 || bindN (at40 d.w (e *! d.k +! k)) fun v => (2 *! a ≤! v && v ≤! 2 *! b))) (m +! 1 -! l)
noncomputable def edges (d : Data) (f : Nat) (p : TP) (v : VP) (cp : CP) (ep : EP) (mesh span : Nat → Nat) :=
  knots d && (Nat.shiftRight p.roots 72 =! 0) &&
  every (fun i => commonSlabs d f i p cp ep mesh span) 3 &&
  every (checkNode d f v mesh) v.nn && every (checkProj d f cp ep mesh) cp.ns
end Cert
