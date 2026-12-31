module
public import T31.Edges

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
namespace Cert
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
noncomputable def huge4 := Nat.shiftLeft 1 320
noncomputable def idx4 (v i : Nat) := huge4 +! atN v 48 i -! 1099511627776
noncomputable def s4 (x : Nat) (flip : Bool) := bif flip then 2 *! huge4 -! x else x
noncomputable def scale4 (x a : Nat) := huge4 +! x *! a -! huge4 *! a
noncomputable def times4 (x y : Nat) :=
  huge4 +! x *! y +! huge4 *! huge4 -! huge4 *! (x +! y)
noncomputable def plus4 (x y : Nat) := x +! y -! huge4
noncomputable def max4 (x a b : Nat) := scale4 x (bif x ≤! huge4 then a else b)
noncomputable def jumpNum (p q : Nat) (f : Nat → Nat) (i : Nat) :=
  huge4 +! p *! f (i +! 1) +! q *! f (i -! 1) -! (p +! q) *! f i
noncomputable def test4 (x m : Nat) := x +! U *! m -! huge4
noncomputable def spike4 (d : Data) (dr l g cert : Nat) :=
  bindN (dr /! 2) fun e =>
  bindN (at40 d.kn l) fun r =>
  bindN (r -! at40 d.kn (l -! 1)) fun p =>
  bindN (at40 d.kn (l +! 1) -! r) fun q =>
  bindN (p *! q) fun den =>
  bindN (e *! d.k +! l) fun t =>
  let jump := jumpNum p q
  let flip := Nat.testBit dr 0
  bindN (s4 (jump (at56 d.B) t) flip) fun B =>
  bindN (s4 (jump (at40 d.w) t) true) fun w =>
  at56 cert 1 *! den +! huge4 +! huge4 *! unit ≤! huge4 +! w *! unit +! U *! den &&
  w *! unit +! U *! den ≤! huge4 *! unit +! at56 cert 2 *! den &&
  bif linked d e then
    bindN (jump (at40 d.A) (opp d e *! d.k +! l)) fun A =>
    bindN (jump (at40 d.m) t) fun m =>
    bindN (at40 d.m t) fun a =>
    bindN (e *! 3 *! d.k +! l) fun i =>
    bindN (i +! d.k) fun j => bindN (j +! d.k) fun k =>
    let f := idx4 d.sb
    bindN (f i) fun b => bindN (f j) fun c => bindN (f k) fun z =>
    bindN (jump f i) fun x => bindN (jump f j) fun y => bindN (jump f k) fun u =>
    let prod := fun r s => plus4 (times4 m r) (scale4 s a)
    bindN (prod b x) fun D => bindN (s4 (prod c y) flip) fun E => bindN (s4 (prod z u) flip) fun F =>
    bindN (scale4 (plus4 A (scale4 B 2)) (unit *! unit)) fun lhs =>
    bindN (4 *! unit *! unit +! times4 b b +! times4 c c +! times4 z z -! 3 *! huge4) fun mag =>
    bindN (scale4 (plus4 (plus4 (times4 b x) (times4 c y)) (times4 z u)) (2 *! a)) fun db =>
    let ok := fun i v den => v +! U *! den ≤! huge4 +! at56 cert i *! den
    ok 0 (lhs +! 2 *! huge4 -! scale4 m mag -! db) (2 *! unit *! den) &&
    bindN (Nat.shiftRight g 80) fun tab =>
    bindN (at56 tab 0 -! U) fun rl => bindN (at56 tab 1 -! U) fun rh =>
    bindN (at56 tab 6 -! U) fun dl => bindN (at56 tab 7 -! U) fun dh =>
    bindN (max4 D dl dh) fun x1 =>
    ok 3 (scale4 (plus4 x1 (max4 (s4 E true) rl rh)) 2) (unit *! den) &&
    ok 4 (scale4 (plus4 x1 (max4 E rl rh)) 2) (unit *! den) &&
    ok 5 (scale4 (max4 F (rl *! dl) (rh *! dh)) 4) (unit *! unit *! den)
  else
    B *! unit +! U *! den ≤! huge4 *! unit +! at56 cert 0 *! den &&
    U ≤! at56 cert 3 && U ≤! at56 cert 4 && U ≤! at56 cert 5
end Cert
