module
public import T31.Point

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
structure CP where
  (ns nl ss it j0 j1 j2 : Nat)
noncomputable def L : Nat := Nat.shiftLeft 1 103
noncomputable def dotK (v : Nat) := atN (v +! Nat.shiftLeft 1 935 +! Nat.shiftLeft 1 1039) 104 9
noncomputable def dotAng (v : Nat) := atN (v +! Nat.shiftLeft 1 623 +! Nat.shiftLeft 1 727) 104 6
noncomputable def diff (x y : Nat) := (x -! y) +! (y -! x)
noncomputable def angw (x w : Nat) := (x -! w) +! Nat.shiftLeft 1 208 -! Nat.shiftLeft (w -! x) 104
noncomputable def angvec (w i j k : Nat) :=
  w +! Nat.shiftLeft 1 728 +! Nat.shiftLeft (i -! w) 104 +! Nat.shiftLeft (j -! w) 312 +! Nat.shiftLeft (k -! w) 520 -!
    (Nat.shiftLeft (w -! i) 208 +! Nat.shiftLeft (w -! j) 416 +! Nat.shiftLeft (w -! k) 624)
noncomputable def prodU (x y : Nat) :=
  (x *! y +! 4 *! U *! U +! off *! unit +! 99999999999 -! U *! (x +! 4 *! y)) /! unit
noncomputable def maxN (a b : Nat) := a +! (b -! a)
-- x uses offset 4U, y uses U. Maximize first over y, then over x.
noncomputable def intervalU (l h a b : Nat) :=
  forceN l fun u => forceN h fun v =>
  maxN (prodU u (bif 4 *! U ≤! u then b else a)) (prodU v (bif 4 *! U ≤! v then b else a))
noncomputable def gterm (g y z : Nat) :=
  intervalU (4 *! U +! at56 y 6 -! at56 z 7) (4 *! U +! at56 y 7 -! at56 z 6) (at56 g 0) (at56 g 1)
noncomputable def coupled (g x y z : Nat) :=
  off +! 2 *! U -! (at56 y 5 +! at56 z 4) +!
  2 *! intervalU (3 *! U +! at56 x 2) (3 *! U +! at56 x 3) (at56 g 2) (at56 g 3) +!
  intervalU (U +! at56 x 0 +! at56 y 0 +! at56 z 0) (U +! at56 x 1 +! at56 y 1 +! at56 z 1) (at56 g 4) (at56 g 5)
noncomputable def curvature (g h x y z : Nat) :=
  forceN (dotK (atN (Nat.shiftRight g 504) 1048 0 *! Nat.shiftRight x 448)) fun s =>
  forceN (dotAng (atN (Nat.shiftRight g 1552) 736 0 *! h)) fun a =>
  forceN ((s +! off *! unit +! 99999999999 -! L) /! unit) fun b =>
  forceN (at56 g (bif L ≤! a then 7 else 8) -! U) fun den =>
  forceN ((a +! off *! den +! den -! 1 -! L) /! den) fun q =>
  forceN (b +! q +! gterm g y z +! coupled g x y z -! 7 *! off) fun k =>
  4 *! ((k *! (at56 g 6 -! U) +! 799999999999) /! 800000000000)
noncomputable def maskJ (n : Nat) := Nat.pred (Nat.shiftLeft 1 (n *! 1248)) /! Nat.pred (Nat.shiftLeft 1 1248)
noncomputable def jumps (g j m : Nat) :=
  forceN (atN m 8 3) fun n => bif n =! 0 then 0 else
  forceN (maskJ n) fun a =>
  forceN (Nat.shiftRight j (1248 *! atN m 8 4)) fun data =>
  forceN (Nat.shiftRight (data *! (Nat.shiftRight g 2288 -! Nat.shiftLeft 1 1144) +!
    Nat.shiftLeft a 1039 +! Nat.shiftLeft a 1143) 1040) fun dots =>
  forceN (Nat.land dots (Nat.shiftLeft a 103)) fun flags =>
  forceN (Nat.land dots (flags -! Nat.shiftRight flags 103)) fun pos =>
  forceN (atN (pos *! Nat.shiftRight m 40) 1248 (n -! 1)) fun total =>
  (total +! unit *! unit -! 1) /! (unit *! unit)
noncomputable def axisCheck (a x y z j h limit : Nat) (lad : Nat → Nat) (k : Nat → Bool) :=
  bindN (lad (atN x 16 2)) fun m =>
  (atN x 24 0 =! atN m 24 0) &&
  (curvature a h (Nat.shiftRight x 48) (Nat.shiftRight y 48) (Nat.shiftRight z 48) ≤! limit) &&
  bindN (jumps a j m) k
noncomputable def charges (d : Data) (f : Nat) (p : TP) (v : CP) (box ax lad : Nat → Nat) :=
  (Nat.shiftRight p.cost (360 *! v.nl) =! 0) && (Nat.shiftRight v.ss (1544 *! v.ns) =! 0) &&
  bindN (weight d f 0) fun i => bindN (weight d f 1) fun j => bindN (weight d f 2) fun k =>
  bindN ((i +! j +! k) /! 3) fun w =>
  bindN (angvec w i j k) fun a => bindN (angvec w j k i) fun b => bindN (angvec w k i j) fun c =>
  every (fun r => bindN (atN p.cost 360 r) fun t => bindN (atN v.it 40 r) fun u =>
    bindN (box (atN u 16 0)) fun g =>
    (atN t 73 0 =! atN g 73 0) &&
    (Nat.testBit g 72 ||
    bindN (Nat.shiftRight t 80) fun m =>
    (at56 m 4 =! at56 (Nat.shiftRight g 80) 0) &&
    bindN (atN v.ss 1544 (atN u 8 2)) fun x => bindN (atN v.ss 1544 (atN u 8 3)) fun y =>
    bindN (atN v.ss 1544 (atN u 8 4)) fun z =>
    (atN x 32 0 =! 67108864 +! atN t 24 0) && (atN y 32 0 =! 83886080 +! atN t 24 1) &&
    (atN z 32 0 =! 100663296 +! atN t 24 2) &&
    bindN (Nat.shiftRight g 136) fun ug =>
    bindN (ax (atN ug 16 0)) fun t0 => bindN (ax (atN ug 16 1)) fun t1 => bindN (ax (atN ug 16 2)) fun t2 =>
    axisCheck t0 x y z v.j0 a (at56 m 0) lad fun j0 =>
    axisCheck t1 y z x v.j1 b (at56 m 1) lad fun j1 =>
    axisCheck t2 z x y v.j2 c (at56 m 2) lad fun j2 =>
    (j0 +! j1 +! j2 ≤! at56 m 3))) v.nl
end Cert
