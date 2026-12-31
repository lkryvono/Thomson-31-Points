module
meta import T31Reader

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Speed
open Nat
-- Signed interval endpoints translated by C. Products in the numerator have
-- 2*C^2 headroom. The comparisons use exact Nat operations only.
def C : Nat := 288230376151711744
def S : Nat := 10000000000
def unit : Nat := 288230386151711744
def mx (x y : Nat) := Nat.add x (Nat.sub y x)
def mn (x y : Nat) := Nat.sub x (Nat.sub x y)
def field (x w i : Nat) := Nat.land (Nat.shiftRight x (Nat.mul w i)) (Nat.sub (Nat.shiftLeft 1 w) 1)
def at64 (x i : Nat) := field x 64 i
def pack64 (x y : Nat) := Nat.lor x (Nat.shiftLeft y 64)
def above (x y : Nat) := Nat.div (Nat.add x (Nat.sub y 1)) y
def plus (x y : Nat) := Nat.sub (Nat.add x y) C
def minus (x y : Nat) := Nat.sub (Nat.add C x) y
def opp (x : Nat) := Nat.sub 576460752303423488 x
def dbl (x : Nat) := plus x x
def raw (x y : Nat) :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul C unit)) (Nat.mul C (Nat.add x y))
def lower (x y : Nat) := Nat.div (raw x y) S
def upper (x y : Nat) := above (raw x y) S
def ratio (x y : Nat) := Nat.div (Nat.sub (Nat.add (Nat.mul x S) (Nat.mul C y)) (Nat.mul C S)) y
def ratioUp (x y : Nat) := opp (ratio (opp x) y)
structure I where
  l : Nat
  h : Nat
def pt (x : Nat) : I := ⟨x,x⟩
def one : I := pt unit
def iv (x i : Nat) : I := ⟨at64 x i,at64 x (Nat.add i 1)⟩
def I.a (x y : I) : I := ⟨plus x.l y.l,plus x.h y.h⟩
def I.s (x y : I) : I := ⟨minus x.l y.h,minus x.h y.l⟩
def I.neg (x : I) : I := ⟨opp x.h,opp x.l⟩
def I.half (x : I) : I := ⟨Nat.shiftRight (Nat.add x.l C) 1,Nat.shiftRight (Nat.add x.h (Nat.add C 1)) 1⟩
def I.quart (x : I) := x.half.half
def I.inv (x : I) : I :=
  ⟨Nat.add C (Nat.div (Nat.mul S S) (Nat.sub x.h C)),Nat.add C (above (Nat.mul S S) (Nat.sub x.l C))⟩
def I.m (x y : I) : I :=
  let p := raw x.l y.l
  let q := raw x.l y.h
  let r := raw x.h y.l
  let t := raw x.h y.h
  ⟨Nat.div (mn (mn p t) (mn q r)) S,above (mx (mx p t) (mx q r)) S⟩
-- A side, squared length, dot product of two radii, inverse, etc.
-- may use nonnegative endpoint order. I.xp permits a signed first interval.
def I.pp (x y : I) : I :=
  ⟨Nat.add C (Nat.div (Nat.mul (Nat.sub x.l C) (Nat.sub y.l C)) S),
   Nat.add C (above (Nat.mul (Nat.sub x.h C) (Nat.sub y.h C)) S)⟩
def I.xp (x y : I) : I :=
  ⟨lower x.l (if Nat.ble C x.l then y.l else y.h),
   upper x.h (if Nat.ble C x.h then y.h else y.l)⟩
def I.pd (x y : I) := x.pp y.inv
def I.d (x y : I) := x.xp y.inv
def I.mag (x : I) := mx x.h (opp x.l)
def I.sq (x : I) : I :=
  let p := mx (mx x.l (opp x.h)) C
  ⟨lower p p, upper x.mag x.mag⟩
def I.cut (x y : I) : I := ⟨mx x.l y.l,mn x.h y.h⟩
structure Side where
  r : I
  u : I
  t : I
  w : I
def side (r : I) : Side :=
  let u := r.pp r
  let t := one.s u.half
  ⟨r,u,t,one.s (t.pp t)⟩
def dot (a b c : Side) := a.t.s (b.t.pp c.t)
def gram (a b c : Side) := (b.w.pp c.w).s (dot a b c).sq
def grams (a b c : Side) :=
  ((gram a b c).cut (gram b a c)).cut (gram c a b)
def isRoot (x z : Nat) : Bool :=
  let y := Nat.mul (Nat.sub x C) S
  Nat.ble (Nat.mul z z) y && Nat.blt y (Nat.mul (Nat.add z 1) (Nat.add z 1))
def roots (g : I) (d u : Nat) :=
  Nat.blt C g.l && Nat.ble g.l g.h && isRoot g.l d && isRoot g.h u
-- Alternating atan with exactly the directed steps through degree 31.
def series (ll hh : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
 | 0,_,_,_,p => p
 | n+1,k,x,y,p =>
   let u := Nat.div (Nat.mul x ll) S
   let v := above (Nat.mul y hh) S
   let q := Nat.sub (Nat.add p (Nat.div x k)) (above v (Nat.add k 2))
   series ll hh n (Nat.add k 4) (Nat.div (Nat.mul u ll) S) (above (Nat.mul v hh) S) q
def small (x y : Nat) (up : Bool) :=
  let l := Nat.div (Nat.mul x S) y
  let h := above (Nat.mul x S) y
  let ll := Nat.div (Nat.mul l l) S
  let hh := above (Nat.mul h h) S
  if up then
    -- upper = ceil(x/1) - floor(x^3/3) + ... - floor(x^31/31) + 1
    let rec go : Nat → Nat → Nat → Nat → Nat → Nat
      | 0,_,_,_,p => Nat.add p 1
      | n+1,k,a,b,p =>
        let u := Nat.div (Nat.mul a ll) S
        let v := above (Nat.mul b hh) S
        go n (Nat.add k 4) (Nat.div (Nat.mul u ll) S) (above (Nat.mul v hh) S)
          (Nat.sub (Nat.add p (above b k)) (Nat.div u (Nat.add k 2)))
    go 8 1 l h 0
  else Nat.sub (series ll hh 8 1 l h C) C
def red (x y : Nat) (up : Bool) :=
  if Nat.blt y (Nat.add x x) then Nat.sub (if up then 7853981634 else 7853981633)
    (small (Nat.sub y x) (Nat.add x y) (!up))
  else small x y up
def atan (x y : Nat) (up : Bool) :=
  if Nat.blt y x then Nat.sub (if up then 15707963268 else 15707963267) (red y x (!up))
  else red x y up
def angle (x d u : Nat) :=
  if Nat.ble C x then Nat.sub 15707963267 (atan (Nat.sub x C) d true)
  else Nat.add 15707963267 (atan (Nat.sub C x) (Nat.add u 1) false)
def angles (a b c : Side) (d u : Nat) :=
  pack64 (angle (dot a b c).h d u) (pack64 (angle (dot b a c).h d u) (angle (dot c a b).h d u))
end Speed
