module
public import T31.Speed

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Speed.G
open Nat
def H : Nat := 70368744177664
def H2 : Nat := 140737488355328
def node (N i : Nat) := field N 896 i
def get (X i : Nat) := field X 96 i
def point (x : Nat) := side (pt (at64 x 0))
def box (x : Nat) := side (iv x 4)
def part (n : Nat) (a b c : Side) :=
  let M : I := ⟨at64 n 3,Nat.add (at64 n 3) 1⟩
  let correction := ((a.u.s (b.u.a c.u)).xp M).d (b.r.pp c.r)
  plus (plus (at64 n 1) ((pt (at64 n 2)).xp (b.u.a c.u)).l) correction.l
def curv (x y z : Nat) (a b c : Side) (G D : I) (W : Nat) :=
  let uv := b.u.a c.u
  let nn := plus (at64 x 6) ((pt (at64 x 10)).xp uv).h
  let nn := plus nn (dbl (plus (at64 y 7) (at64 z 7)))
  let nn := plus nn (((pt (at64 x 13)).s ((iv x 11).xp uv)).d (b.r.pp c.r)).h
  let e := ((iv y 8).xp b.r).s ((iv z 8).xp c.r)
  let nn := plus nn ((⟨dbl e.l,dbl e.h⟩ : I).m (b.u.s c.u) |>.d (((a.u.pp a.r).pp b.r).pp c.r)).h
  let f := one.a a.t
  let d := (f.s b.t).s c.t
  let bi := (a.r.pp f).half
  let factor := ((dot a b c).xp a.r).d G
  let ci := ((one.s ((pt (Nat.add C 7500000000)).pp a.u)).d bi).a factor
  let qi := one.s (factor.xp a.r)
  let qj := (((dot c a b).m ci).s (a.r.pp b.t)).d bi
  let qk := (((dot b a c).m ci).s (a.r.pp c.t)).d bi
  let q := (one.s (((b.t.a c.t).pp (f.a a.u)).pd (f.pp f))).s (((d.xp a.r).m factor).d f)
  let t := plus (upper (at64 W 0) q.h)
    (plus (upper (at64 W 1) (plus qi.mag (plus qj.mag qk.mag)))
      (upper (at64 W 2) (mx qi.mag (mx qj.mag qk.mag))))
  let M := Nat.sub (plus nn ((pt t).d D).h) C
  let r := at64 x 0
  let h := mx (Nat.sub r a.r.l) (Nat.sub a.r.h r)
  above (Nat.mul M (Nat.mul h h)) 800000000000000000000
structure Geometry where
  N : Nat
  W : Nat
  hints : Nat
  f : Nat
  x : Nat
  y : Nat
  z : Nat
-- Six upper-triangular pairs (163,163)..(165,165).
def jOf (q : Nat) := Nat.add 163 (if Nat.blt q 3 then 0 else if Nat.beq q 5 then 2 else 1)
def kOf (q : Nat) := Nat.add 163 (if Nat.blt q 3 then q else if Nat.beq q 5 then 2 else Nat.sub q 2)
def useNode (V : Geometry) (n : Nat) :=
  let q := Nat.div n 162
  let x := node V.N (Nat.mod n 162)
  let y := node V.N (jOf q)
  let z := node V.N (kOf q)
  let a := point x
  let b := point y
  let c := point z
  let d := box x
  let e := box y
  let f := box z
  let g := gram a b c
  let G := grams d e f
  let hints := field V.hints 256 n
  let dl := at64 hints 0
  let du := at64 hints 1
  let l := at64 hints 2
  let u := at64 hints 3
  let D : I := ⟨Nat.add C l, Nat.add (Nat.add C u) 1⟩
  let loss := Nat.add (curv x y z d e f G D V.W)
    (Nat.add (curv y z x e f d G D V.W) (curv z x y f d e G D V.W))
  let value := plus (part x a b c) (plus (part y b a c) (part z c a b))
  roots g dl du && roots G l u &&
    Nat.beq value (Nat.add (Nat.sub C H) (Nat.add loss (get V.f n))) &&
    Nat.beq (get V.x n) (angle (dot a b c).h dl du) &&
    Nat.beq (get V.y n) (angle (dot b a c).h dl du) &&
    Nat.beq (get V.z n) (angle (dot c a b).h dl du)
def batch (V : Geometry) (base : Nat) : Nat → Bool
  | 0 => true
  | n+1 => useNode V (Nat.add base n) && batch V base n
-- Diameter mask. A radius > .850 on all three sides is impossible.
def tail (N : Nat) : Nat → Bool
  | 0 => true
  | n+1 => Nat.blt (Nat.add C 8500000000) (at64 (node N (Nat.add 162 n)) 0) && tail N n
end Speed.G
