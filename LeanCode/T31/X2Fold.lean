module
public import T31.Geo

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Pilot.F
open Nat

-- Six width-32 cell hulls and nine nodes on one sorted root slab.
-- The 1D bounds themselves are inputs.
def node (N i : Nat) := field N 1024 i
def cell (D i : Nat) := field D 768 i
def union (a b : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k+1 =>
      let x := at64 a k
      let y := at64 b k
      let v := if Nat.beq (Nat.land (Nat.shiftRight 2773 k) 1) 1 then mx x y else mn x y
      Nat.lor (go k) (Nat.shiftLeft v (Nat.mul k 64))
  go 12
def fpart (n : Nat) (a b c : Side) :=
  let q := b.u.a c.u
  let m := (iv n 4).m (a.u.s q)
  let r := b.r.m c.r
  let bot := if Nat.blt m.l C then r.l else r.h
  plus (plus (at64 n 1) (lower (at64 n 2) q.h)) (ratio m.l (Nat.sub bot C))
def vx (N V i j k : Nat) :=
  let x := node N i
  let y := node N j
  let z := node N k
  let a := side (pt (at64 x 0))
  let b := side (pt (at64 y 0))
  let c := side (pt (at64 z 0))
  let g := gram a b c
  let d := at64 V 0
  let u := at64 V 1
  let f := plus (fpart x a b c) (plus (fpart y b a c) (fpart z c a b))
  roots g d u && Nat.beq (Nat.shiftRight V 128) (pack64 f (angles a b c d u))
def curvature (x y z : Nat) (a b c : Side) (gi : I) (dl dh wb wd : Nat) :=
  let s := b.u.a c.u
  let ij := (b.r.m c.r).inv
  let rij := (a.u.m a.r).inv
  let K := plus (at64 x 0) ((iv x 1).m s).h
  let K := plus K (dbl (plus (at64 y 9) (at64 z 9)))
  let K := plus K (((iv x 5).s ((iv x 3).m s)).m ij).h
  let X := ((b.r.m (iv y 10)).s (c.r.m (iv z 10))).m (b.u.s c.u)
  let K := plus (plus K (dbl ((X.m rij).m ij).h)) (at64 x 7)
  let ai := dot a b c
  let bi := (a.r.m (one.s a.u.quart)).inv
  let b1 := one.s (a.u.m (pt (Nat.add C 30000000000))).quart
  let pj := ((dot c a b).m bi).neg
  let pk := ((dot b a c).m bi).neg
  let h := (a.r.m ai).m gi
  let qi := one.s (a.r.m h)
  let f := b1.m bi
  let qj := ((((a.r.m b.t).m bi).neg).s (pj.m f)).s (pj.m h)
  let qk := ((((a.r.m c.t).m bi).neg).s (pk.m f)).s (pk.m h)
  let e := (one.a a.t).inv
  let d := ((one.a a.t).s b.t).s c.t
  let p1 := one.s ((((b.t.a c.t).m ((one.a a.t).a a.u)).m e).m e)
  let da := (d.m ai).neg
  let sq := ((one.s b.t).m (one.s c.t)).sq.quart
  let q := mn ((qi.a qj).a qk).h
    (plus p1.h (mx C (((a.u.m (pt (mx C (mn da.h sq.h)))).m e).m gi).h))
  let num := plus (upper wb q) (upper wd (plus qi.mag (plus qj.mag qk.mag)))
  let K := plus K (ratioUp num (if Nat.ble C num then dl else dh))
  let step := minus a.r.h a.r.l
  Nat.sub (upper (mx K C) (upper step step)) C
def block (N D i p : Nat) : Nat × Side :=
  let wide := Nat.beq i 8
  let b := Nat.land (Nat.shiftRight i p) 1
  let j := Nat.add (Nat.mul p 3) b
  let k := Nat.add (Nat.mul p 2) b
  let c := cell D k
  (if wide then union c (cell D (Nat.add k 1)) else c,
   side ⟨at64 (node N j) 0,at64 (node N (Nat.add j (if wide then 2 else 1))) 0⟩)
def bx (N D W B i : Nat) :=
  let (x,a) := block N D i 0
  let (y,b) := block N D i 1
  let (z,c) := block N D i 2
  let g := grams a b c
  let dl := at64 B 0
  let u := at64 B 1
  let dh := mn S (Nat.add u 1)
  let wb := Nat.div (Nat.add (at64 W 0) (at64 W 5)) 2
  let wd := minus (at64 W 5) wb
  let e := curvature x y z a b c g.inv dl dh wb wd
  let f := curvature y z x b c a g.inv dl dh wb wd
  let h := curvature z x y c a b g.inv dl dh wb wd
  Nat.blt (Nat.add C 10000000) g.l && roots g dl u &&
    Nat.beq (Nat.shiftRight B 128) (Nat.add (above (Nat.add e (Nat.add f h)) 8) 1)
def vertices (N : Nat) : Nat → Nat → Bool
  | _,0 => true
  | V,n+1 => vx N (field V 384 n) (Nat.mod n 3) (Nat.add 3 (Nat.mod (Nat.div n 3) 3)) (Nat.add 6 (Nat.div n 9)) &&
      vertices N V n
def boxes (N D W B : Nat) : Nat → Bool
  | 0 => true
  | n+1 => bx N D W (field B 192 n) n && boxes N D W B n
end Pilot.F
