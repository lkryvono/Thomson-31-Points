module
public import T31.Fast
public import T31.AuxRad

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
noncomputable def scaleP : Nat := 100000000000000000000000000000000
noncomputable def dd : Nat := 2 *! unit *! unit
noncomputable def rB : Nat := 281474976710656
noncomputable def testP (r : Nat) (ok : Nat → Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_,_,_,_ => true
  | n+1,p,q,d,e,f,g =>
    bindN (24 -! n) fun l => bindN (2 *! l -! 1) fun k =>
    bindN ((k *! (dd *! p +! r *! big) -! (k *! r *! p +! (l -! 1) *! dd *! q)) /! (l *! dd)) fun v =>
    bindN (e +! k *! p -! k *! big) fun u => bindN (g +! k *! d -! k *! big) fun w =>
    bindN ((big *! scaleP +! v *! unit -! big *! unit) /! scaleP) fun y =>
    bindN ((big *! scaleP *! unit +! r *! w +! unit *! unit *! big -!
      (r *! big +! unit *! unit *! u)) /! (scaleP *! unit)) fun z =>
    ok (l -! 1) y z && testP r ok n v p u d w f
noncomputable def leg (r : Nat) (ok : Nat → Nat → Nat → Bool) :=
  testP (r *! r) ok 24 (big +! scaleP) big big big big big
noncomputable def radialAt (i : Nat) :=
  bindN (85200000000 +! i *! 100000000) fun r =>
  atN Radq24 96 i +! 50000 ≤! unit *! unit /! r &&
  atN Radq25 96 i +! 25000 ≤! r *! r /! unit &&
  bindN (IvCosts (i -! 1)) fun a => bindN (IvCosts i) fun b => bindN (IvCosts (minN (i +! 1) 1148)) fun c =>
  leg r fun j y z =>
    bindN (at40 b j) fun v =>
    atN (rad j) 96 i +! 2 *! (y +! 2 +! v) ≤! 2 *! big +! 4 *! unit &&
    big +! 1 +! ((atN Fourthbound 48 j *! unit +! 7999999) /! 8000000) ≤!
        z +! 8000000 *! minN v (minN (at40 a j) (at40 c j))
noncomputable def laneBias := Nat.pred (Nat.shiftLeft 1 2496) /! Nat.pred (Nat.shiftLeft 1 104) *! L
noncomputable def fieldP (a i : Nat) := atN a 104 (23 -! i)
noncomputable def biasOK (a : Nat) := Nat.shiftRight a 2496 =! 1
noncomputable def witnessP (d : Data) (k x : Nat) (mesh span : Nat → Nat) :=
  bindN (at40 d.kn k) fun a =>
  bindN (bif k +! 2 =! d.k then 106230000000 else at40 d.kn (k +! 1)) fun b =>
  bindN ((b -! a +! 127) /! 128) fun h =>
  bindN (a +! ((b -! a) *! x) /! 128) fun r =>
  bindN (mesh (k *! 128 +! x)) fun m => bindN (span k) fun s =>
  (at40 m 0 =! r) && (at40 s 0 =! a) && (2 *! r *! at40 m 1 ≤! unit *! unit) &&
  (unit *! unit *! unit *! unit ≤! at40 s 1 *! a *! a *! a) &&
  bindN (Nat.shiftRight m 752 +! laneBias) fun t => bindN (Nat.shiftRight s 752 +! laneBias) fun z =>
  biasOK t && biasOK z && leg r fun i y q =>
    bindN (fieldP t i) fun p => bindN (fieldP z i) fun j =>
    p ≤! L +! rB && L ≤! p +! rB && j ≤! L +! rB && L ≤! j +! rB &&
    (L +! y +! 2 ≤! p +! big) &&
    (L +! big +! 1 +! (h *! h *! atN Fourthbound 48 i +! 799999999999) /! 800000000000 ≤! j +! q)
end Cert
