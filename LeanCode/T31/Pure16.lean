module
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace G16
namespace Pilot
open Nat
-- Signed interval endpoints translated by C. Products in the numerator have
-- 2*C^2 headroom. The comparisons use exact Nat operations only.
noncomputable def C : Nat := 288230376151711744
noncomputable def S : Nat := 10000000000
noncomputable def unit : Nat := 288230386151711744
noncomputable def mx (x y : Nat) := Nat.add x (Nat.sub y x)
noncomputable def mn (x y : Nat) := Nat.sub x (Nat.sub x y)
noncomputable def field (x w i : Nat) := Nat.land (Nat.shiftRight x (Nat.mul w i)) (Nat.sub (Nat.shiftLeft 1 w) 1)
noncomputable def at64 (x i : Nat) := field x 64 i
noncomputable def pack64 (x y : Nat) := Nat.lor x (Nat.shiftLeft y 64)
noncomputable def above (x y : Nat) := Nat.div (Nat.add x (Nat.sub y 1)) y
noncomputable def plus (x y : Nat) := Nat.sub (Nat.add x y) C
noncomputable def minus (x y : Nat) := Nat.sub (Nat.add C x) y
noncomputable def opp (x : Nat) := Nat.sub 576460752303423488 x
noncomputable def dbl (x : Nat) := plus x x
noncomputable def raw (x y : Nat) :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul C unit)) (Nat.mul C (Nat.add x y))
noncomputable def lower (x y : Nat) := Nat.div (raw x y) S
noncomputable def upper (x y : Nat) := above (raw x y) S
noncomputable def ratio (x y : Nat) := Nat.div (Nat.sub (Nat.add (Nat.mul x S) (Nat.mul C y)) (Nat.mul C S)) y
noncomputable def ratioUp (x y : Nat) := opp (ratio (opp x) y)
structure I where
  l : Nat
  h : Nat
noncomputable def pt (x : Nat) : I := ⟨x,x⟩
noncomputable def one : I := pt unit
noncomputable def iv (x i : Nat) : I := ⟨at64 x i,at64 x (Nat.add i 1)⟩
noncomputable def I.a (x y : I) : I := ⟨plus x.l y.l,plus x.h y.h⟩
noncomputable def I.s (x y : I) : I := ⟨minus x.l y.h,minus x.h y.l⟩
noncomputable def I.neg (x : I) : I := ⟨opp x.h,opp x.l⟩
noncomputable def I.half (x : I) : I := ⟨Nat.shiftRight (Nat.add x.l C) 1,Nat.shiftRight (Nat.add x.h (Nat.add C 1)) 1⟩
noncomputable def I.quart (x : I) := x.half.half
noncomputable def I.inv (x : I) : I :=
  ⟨Nat.add C (Nat.div (Nat.mul S S) (Nat.sub x.h C)),Nat.add C (above (Nat.mul S S) (Nat.sub x.l C))⟩
noncomputable def I.m (x y : I) : I :=
  let p := raw x.l y.l
  let q := raw x.l y.h
  let r := raw x.h y.l
  let t := raw x.h y.h
  ⟨Nat.div (mn (mn p t) (mn q r)) S,above (mx (mx p t) (mx q r)) S⟩
noncomputable def I.d (x y : I) := x.m y.inv
noncomputable def I.mag (x : I) := mx x.h (opp x.l)
noncomputable def I.sq (x : I) : I :=
  let p := mx (mx x.l (opp x.h)) C
  ⟨lower p p, upper x.mag x.mag⟩
noncomputable def I.cut (x y : I) : I := ⟨mx x.l y.l,mn x.h y.h⟩
structure Side where
  r : I
  u : I
  t : I
  w : I
noncomputable def side (r : I) : Side :=
  let u := r.sq
  let t := one.s u.half
  ⟨r,u,t,one.s t.sq⟩
noncomputable def dot (a b c : Side) := a.t.s (b.t.m c.t)
noncomputable def gram (a b c : Side) := (b.w.m c.w).s (dot a b c).sq
noncomputable def grams (a b c : Side) :=
  ((gram a b c).cut (gram b a c)).cut (gram c a b)
noncomputable def isRoot (x z : Nat) : Bool :=
  let y := Nat.mul (Nat.sub x C) S
  Nat.ble (Nat.mul z z) y && Nat.blt y (Nat.mul (Nat.add z 1) (Nat.add z 1))
noncomputable def roots (g : I) (d u : Nat) :=
  Nat.blt C g.l && Nat.ble g.l g.h && isRoot g.l d && isRoot g.h u
-- Alternating atan with exactly the directed steps through degree 31.
noncomputable def series (ll hh : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
 | 0,_,_,_,p => p
 | n+1,k,x,y,p =>
   let u := Nat.div (Nat.mul x ll) S
   let v := above (Nat.mul y hh) S
   let q := Nat.sub (Nat.add p (Nat.div x k)) (above v (Nat.add k 2))
   series ll hh n (Nat.add k 4) (Nat.div (Nat.mul u ll) S) (above (Nat.mul v hh) S) q
noncomputable def small (x y : Nat) (up : Bool) :=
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
noncomputable def red (x y : Nat) (up : Bool) :=
  if Nat.blt y (Nat.add x x) then Nat.sub (if up then 7853981634 else 7853981633)
    (small (Nat.sub y x) (Nat.add x y) (!up))
  else small x y up
noncomputable def atan (x y : Nat) (up : Bool) :=
  if Nat.blt y x then Nat.sub (if up then 15707963268 else 15707963267) (red y x (!up))
  else red x y up
noncomputable def angle (x d u : Nat) :=
  if Nat.ble C x then Nat.sub 15707963267 (atan (Nat.sub x C) d true)
  else Nat.add 15707963267 (atan (Nat.sub C x) (Nat.add u 1) false)
noncomputable def angles (a b c : Side) (d u : Nat) :=
  pack64 (angle (dot a b c).h d u) (pack64 (angle (dot b a c).h d u) (angle (dot c a b).h d u))
end Pilot

namespace Pilot.F
open Nat

-- Six width-32 cell hulls and nine nodes on one sorted root slab.
-- The 1D bounds themselves are inputs.
noncomputable def node (N i : Nat) := field N 1024 i
noncomputable def cell (D i : Nat) := field D 768 i
noncomputable def union (a b : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k+1 =>
      let x := at64 a k
      let y := at64 b k
      let v := if Nat.beq (Nat.land (Nat.shiftRight 2773 k) 1) 1 then mx x y else mn x y
      Nat.lor (go k) (Nat.shiftLeft v (Nat.mul k 64))
  go 12
noncomputable def fpart (n : Nat) (a b c : Side) :=
  let q := b.u.a c.u
  let m := (iv n 4).m (a.u.s q)
  let r := b.r.m c.r
  let bot := if Nat.blt m.l C then r.l else r.h
  plus (plus (at64 n 1) (lower (at64 n 2) q.h)) (ratio m.l (Nat.sub bot C))
noncomputable def vx (N V i j k : Nat) :=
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
noncomputable def curvature (x y z : Nat) (a b c : Side) (gi : I) (dl dh wb wd : Nat) :=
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
noncomputable def block (N D i p : Nat) : Nat × Side :=
  let wide := Nat.beq i 8
  let b := Nat.land (Nat.shiftRight i p) 1
  let j := Nat.add (Nat.mul p 3) b
  let k := Nat.add (Nat.mul p 2) b
  let c := cell D k
  (if wide then union c (cell D (Nat.add k 1)) else c,
   side ⟨at64 (node N j) 0,at64 (node N (Nat.add j (if wide then 2 else 1))) 0⟩)
noncomputable def bx (N D W B i : Nat) :=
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
noncomputable def vertices (N : Nat) : Nat → Nat → Bool
  | _,0 => true
  | V,n+1 => vx N (field V 384 n) (Nat.mod n 3) (Nat.add 3 (Nat.mod (Nat.div n 3) 3)) (Nat.add 6 (Nat.div n 9)) &&
      vertices N V n
noncomputable def boxes (N D W B : Nat) : Nat → Bool
  | 0 => true
  | n+1 => bx N D W (field B 192 n) n && boxes N D W B n
end Pilot.F

namespace Pilot.F
open Nat
noncomputable def mask (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
noncomputable def ones (n : Nat) := Nat.div (mask (Nat.mul 96 n)) (mask 96)
noncomputable def high (n : Nat) := Nat.shiftLeft (ones n) 95
noncomputable def col (n x b w : Nat) := Nat.land (Nat.shiftRight x b) (Nat.mul (ones n) (mask w))
noncomputable def ge (n x y : Nat) := Nat.land (high n) (Nat.sub (Nat.add (high n) x) y)
noncomputable def label (n T b : Nat) :=
  Nat.add (Nat.mul 6 (col n T (Nat.add b 4) 4)) (col n T b 4)
noncomputable def keys (n T : Nat) :=
  let a := label n T 48
  let b := label n T 56
  let c := label n T 64
  let k := Nat.add (Nat.shiftLeft a 12) (Nat.add (Nat.shiftLeft b 6) c)
  let next := Nat.lor (Nat.shiftRight k 96) (Nat.shiftLeft 262143 (Nat.mul 96 (Nat.sub n 1)))
  let ok := Nat.land (ge n b a) (Nat.land (ge n c b) (ge n next (Nat.add k (ones n))))
  let small := Nat.mul (ones n) 5
  let valid := Nat.land (ge n small (col n T 48 4)) (ge n small (col n T 52 4))
  let valid := Nat.land valid (Nat.land (ge n small (col n T 56 4)) (ge n small (col n T 60 4)))
  let valid := Nat.land valid (Nat.land (ge n small (col n T 64 4)) (ge n small (col n T 68 4)))
  Nat.beq (Nat.shiftRight T (Nat.mul 96 n)) 0 && Nat.beq (Nat.land valid ok) (high n)
noncomputable def eqMask (n X j : Nat) :=
  Nat.land (ones n) (Nat.shiftRight (Nat.sub (Nat.shiftLeft (ones n) 8) (Nat.xor X (Nat.mul j (ones n)))) 8)
noncomputable def weigh (n W X : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (weigh n W X k) (Nat.mul (eqMask n X k) (Nat.sub (at64 W k) C))
noncomputable def transfer (d k : Nat) :=
  if Nat.blt k 5 then opp (at64 d (Nat.sub 15 (Nat.mul k 2)))
  else if Nat.beq k 5 then C else at64 d (Nat.sub (Nat.mul 2 k) 6)
noncomputable def gains (n d X : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (gains n d X k) (Nat.mul (eqMask n X k) (transfer d k))
noncomputable def part (N W n T j i alpha : Nat) :=
  let b := Nat.add 48 (Nat.mul j 8)
  let u := col n T (Nat.add b 4) 4
  let o := col n T b 4
  let t := Nat.sub (Nat.add o (Nat.mul 5 (ones n))) u
  let x := gains n (node N (Nat.add i (Nat.mul 3 j))) t 11
  Nat.add (Nat.mul S x) (Nat.mul alpha (weigh n W u 6))
noncomputable def price (N W V n T v : Nat) :=
  let p := field V 384 v
  let x := part N W n T 0 (Nat.mod v 3) (at64 p 3)
  let y := part N W n T 1 (Nat.mod (Nat.div v 3) 3) (at64 p 4)
  let z := part N W n T 2 (Nat.div v 9) (at64 p 5)
  Nat.add (Nat.mul (ones n) (Nat.mul (at64 p 2) S)) (Nat.add x (Nat.add y z))
noncomputable def route (b k j : Nat) :=
  let base := Nat.land 1 (Nat.shiftRight b j)
  let top := Nat.land 1 (Nat.shiftRight k j)
  Nat.add base (if Nat.beq b 8 then Nat.add top top else top)
noncomputable def corner (b k : Nat) :=
  Nat.add (route b k 0) (Nat.add (Nat.mul 3 (route b k 1)) (Nat.mul 9 (route b k 2)))
noncomputable def all8 (N W V n T cost b : Nat) : Nat → Nat
 | 0 => high n
 | k+1 => Nat.land (ge n (price N W V n T (corner b k)) cost) (all8 N W V n T cost b k)
noncomputable def paid (N W V B n T b : Nat) :=
  let loss := at64 B (Nat.add 2 (Nat.mul 3 b))
  let cost := Nat.mul S (Nat.add (col n T 0 48) (Nat.mul (ones n) (Nat.add (Nat.mul 4 C) loss)))
  all8 N W V n T cost b 8
noncomputable def root (N W V B T : Nat) :=
  Nat.xor (high 8436) (paid N W V B 8436 T 8)
noncomputable def children (N W V B n T active : Nat) : Nat → Bool
 | 0 => true
 | k+1 => Nat.beq (Nat.land active (paid N W V B n T k)) active && children N W V B n T active k
-- Sparse gather. Every set bit in the root residue must occur, and every
-- gathered record is compared with all 96 bits of its actual source.
noncomputable def gather (T I R : Nat) : Nat → Nat
 | 0 => 0
 | k+1 =>
   let i := field I 16 k
   let bit := if Nat.blt i 8436 && Nat.beq (field T 96 i) (field R 96 k)
     then Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 i)) else 1
   Nat.lor bit (gather T I R k)
noncomputable def sparse (T M I R : Nat) := Nat.beq (gather T I R 37) M
end Pilot.F

namespace Pilot.F
open Nat
structure Axis where
  w : Nat
  d₀ : Nat
  d₁ : Nat
  d₂ : Nat
noncomputable def axis (N W n T j : Nat) : Axis :=
  let b := Nat.add 48 (Nat.mul j 8)
  let u := col n T (Nat.add b 4) 4
  let o := col n T b 4
  let t := Nat.sub (Nat.add o (Nat.mul 5 (ones n))) u
  let k := Nat.mul j 3
  ⟨weigh n W u 6, gains n (node N k) t 11,
   gains n (node N (Nat.add k 1)) t 11, gains n (node N (Nat.add k 2)) t 11⟩
noncomputable def Axis.fee (x : Axis) (i : Nat) := if Nat.beq i 0 then x.d₀ else if Nat.beq i 1 then x.d₁ else x.d₂
structure Shared where
  x : Axis
  y : Axis
  z : Axis
  vec : Nat
  n : Nat
  V : Nat
  B : Nat
noncomputable def shared (N W V B n T : Nat) : Shared :=
  ⟨axis N W n T 0,axis N W n T 1,axis N W n T 2,col n T 0 48,n,V,B⟩
noncomputable def vertexAll (g : Shared) (i : Nat) :=
  let p := field g.V 384 i
  let F := Nat.mul (ones g.n) (at64 p 2)
  let G := Nat.add (g.x.fee (Nat.mod i 3)) (Nat.add (g.y.fee (Nat.mod (Nat.div i 3) 3)) (g.z.fee (Nat.div i 9)))
  let sum := Nat.add (Nat.mul (at64 p 3) g.x.w) (Nat.add (Nat.mul (at64 p 4) g.y.w) (Nat.mul (at64 p 5) g.z.w))
  Nat.add (Nat.mul S (Nat.add F G)) sum
-- One named price vector per vertex. The minimum uses a parallel
-- comparison and a mask selected by expanding the guard bits.
noncomputable def mid (n x y : Nat) :=
  let t := Nat.shiftRight (ge n x y) 95
  Nat.xor x (Nat.land (Nat.xor x y) (Nat.sub (Nat.shiftLeft t 96) t))
noncomputable def cost (g : Shared) (b : Nat) :=
  let loss := at64 g.B (Nat.add 2 (Nat.mul 3 b))
  Nat.mul S (Nat.add g.vec (Nat.mul (ones g.n) (Nat.add (Nat.mul 4 C) loss)))
-- Start
noncomputable def v0 (g : Shared) := vertexAll g 0
noncomputable def v1 (g : Shared) := vertexAll g 1
noncomputable def v2 (g : Shared) := vertexAll g 2
noncomputable def v3 (g : Shared) := vertexAll g 3
noncomputable def v4 (g : Shared) := vertexAll g 4
noncomputable def v5 (g : Shared) := vertexAll g 5
noncomputable def v6 (g : Shared) := vertexAll g 6
noncomputable def v7 (g : Shared) := vertexAll g 7
noncomputable def v8 (g : Shared) := vertexAll g 8
noncomputable def v9 (g : Shared) := vertexAll g 9
noncomputable def v10 (g : Shared) := vertexAll g 10
noncomputable def v11 (g : Shared) := vertexAll g 11
noncomputable def v12 (g : Shared) := vertexAll g 12
noncomputable def v13 (g : Shared) := vertexAll g 13
noncomputable def v14 (g : Shared) := vertexAll g 14
noncomputable def v15 (g : Shared) := vertexAll g 15
noncomputable def v16 (g : Shared) := vertexAll g 16
noncomputable def v17 (g : Shared) := vertexAll g 17
noncomputable def v18 (g : Shared) := vertexAll g 18
noncomputable def v19 (g : Shared) := vertexAll g 19
noncomputable def v20 (g : Shared) := vertexAll g 20
noncomputable def v21 (g : Shared) := vertexAll g 21
noncomputable def v22 (g : Shared) := vertexAll g 22
noncomputable def v23 (g : Shared) := vertexAll g 23
noncomputable def v24 (g : Shared) := vertexAll g 24
noncomputable def v25 (g : Shared) := vertexAll g 25
noncomputable def v26 (g : Shared) := vertexAll g 26
noncomputable def ok0 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v0 g) (cost g 0)) (ge g.n (v1 g) (cost g 0))) (Nat.land (ge g.n (v3 g) (cost g 0)) (ge g.n (v4 g) (cost g 0)))) (Nat.land (Nat.land (ge g.n (v9 g) (cost g 0)) (ge g.n (v10 g) (cost g 0))) (Nat.land (ge g.n (v12 g) (cost g 0)) (ge g.n (v13 g) (cost g 0)))))
noncomputable def ok1 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v1 g) (cost g 1)) (ge g.n (v2 g) (cost g 1))) (Nat.land (ge g.n (v4 g) (cost g 1)) (ge g.n (v5 g) (cost g 1)))) (Nat.land (Nat.land (ge g.n (v10 g) (cost g 1)) (ge g.n (v11 g) (cost g 1))) (Nat.land (ge g.n (v13 g) (cost g 1)) (ge g.n (v14 g) (cost g 1)))))
noncomputable def ok2 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v3 g) (cost g 2)) (ge g.n (v4 g) (cost g 2))) (Nat.land (ge g.n (v6 g) (cost g 2)) (ge g.n (v7 g) (cost g 2)))) (Nat.land (Nat.land (ge g.n (v12 g) (cost g 2)) (ge g.n (v13 g) (cost g 2))) (Nat.land (ge g.n (v15 g) (cost g 2)) (ge g.n (v16 g) (cost g 2)))))
noncomputable def ok3 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v4 g) (cost g 3)) (ge g.n (v5 g) (cost g 3))) (Nat.land (ge g.n (v7 g) (cost g 3)) (ge g.n (v8 g) (cost g 3)))) (Nat.land (Nat.land (ge g.n (v13 g) (cost g 3)) (ge g.n (v14 g) (cost g 3))) (Nat.land (ge g.n (v16 g) (cost g 3)) (ge g.n (v17 g) (cost g 3)))))
noncomputable def ok4 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v9 g) (cost g 4)) (ge g.n (v10 g) (cost g 4))) (Nat.land (ge g.n (v12 g) (cost g 4)) (ge g.n (v13 g) (cost g 4)))) (Nat.land (Nat.land (ge g.n (v18 g) (cost g 4)) (ge g.n (v19 g) (cost g 4))) (Nat.land (ge g.n (v21 g) (cost g 4)) (ge g.n (v22 g) (cost g 4)))))
noncomputable def ok5 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v10 g) (cost g 5)) (ge g.n (v11 g) (cost g 5))) (Nat.land (ge g.n (v13 g) (cost g 5)) (ge g.n (v14 g) (cost g 5)))) (Nat.land (Nat.land (ge g.n (v19 g) (cost g 5)) (ge g.n (v20 g) (cost g 5))) (Nat.land (ge g.n (v22 g) (cost g 5)) (ge g.n (v23 g) (cost g 5)))))
noncomputable def ok6 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v12 g) (cost g 6)) (ge g.n (v13 g) (cost g 6))) (Nat.land (ge g.n (v15 g) (cost g 6)) (ge g.n (v16 g) (cost g 6)))) (Nat.land (Nat.land (ge g.n (v21 g) (cost g 6)) (ge g.n (v22 g) (cost g 6))) (Nat.land (ge g.n (v24 g) (cost g 6)) (ge g.n (v25 g) (cost g 6)))))
noncomputable def ok7 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v13 g) (cost g 7)) (ge g.n (v14 g) (cost g 7))) (Nat.land (ge g.n (v16 g) (cost g 7)) (ge g.n (v17 g) (cost g 7)))) (Nat.land (Nat.land (ge g.n (v22 g) (cost g 7)) (ge g.n (v23 g) (cost g 7))) (Nat.land (ge g.n (v25 g) (cost g 7)) (ge g.n (v26 g) (cost g 7)))))
noncomputable def ok8 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v0 g) (cost g 8)) (ge g.n (v2 g) (cost g 8))) (Nat.land (ge g.n (v6 g) (cost g 8)) (ge g.n (v8 g) (cost g 8)))) (Nat.land (Nat.land (ge g.n (v18 g) (cost g 8)) (ge g.n (v20 g) (cost g 8))) (Nat.land (ge g.n (v24 g) (cost g 8)) (ge g.n (v26 g) (cost g 8)))))
noncomputable def sparsePass (g : Shared) := Nat.beq (high g.n) (Nat.land (Nat.land (Nat.land (ok0 g) (ok1 g)) (Nat.land (ok2 g) (ok3 g))) (Nat.land (Nat.land (ok4 g) (ok5 g)) (Nat.land (ok6 g) (ok7 g))))
end Pilot.F

namespace Speed
open Nat
-- Signed interval endpoints translated by C. Products in the numerator have
-- 2*C^2 headroom. The comparisons use exact Nat operations only.
noncomputable def C : Nat := 288230376151711744
noncomputable def S : Nat := 10000000000
noncomputable def unit : Nat := 288230386151711744
noncomputable def mx (x y : Nat) := Nat.add x (Nat.sub y x)
noncomputable def mn (x y : Nat) := Nat.sub x (Nat.sub x y)
noncomputable def field (x w i : Nat) := Nat.land (Nat.shiftRight x (Nat.mul w i)) (Nat.sub (Nat.shiftLeft 1 w) 1)
noncomputable def at64 (x i : Nat) := field x 64 i
noncomputable def pack64 (x y : Nat) := Nat.lor x (Nat.shiftLeft y 64)
noncomputable def above (x y : Nat) := Nat.div (Nat.add x (Nat.sub y 1)) y
noncomputable def plus (x y : Nat) := Nat.sub (Nat.add x y) C
noncomputable def minus (x y : Nat) := Nat.sub (Nat.add C x) y
noncomputable def opp (x : Nat) := Nat.sub 576460752303423488 x
noncomputable def dbl (x : Nat) := plus x x
noncomputable def raw (x y : Nat) :=
  Nat.sub (Nat.add (Nat.mul x y) (Nat.mul C unit)) (Nat.mul C (Nat.add x y))
noncomputable def lower (x y : Nat) := Nat.div (raw x y) S
noncomputable def upper (x y : Nat) := above (raw x y) S
noncomputable def ratio (x y : Nat) := Nat.div (Nat.sub (Nat.add (Nat.mul x S) (Nat.mul C y)) (Nat.mul C S)) y
noncomputable def ratioUp (x y : Nat) := opp (ratio (opp x) y)
structure I where
  l : Nat
  h : Nat
noncomputable def pt (x : Nat) : I := ⟨x,x⟩
noncomputable def one : I := pt unit
noncomputable def iv (x i : Nat) : I := ⟨at64 x i,at64 x (Nat.add i 1)⟩
noncomputable def I.a (x y : I) : I := ⟨plus x.l y.l,plus x.h y.h⟩
noncomputable def I.s (x y : I) : I := ⟨minus x.l y.h,minus x.h y.l⟩
noncomputable def I.neg (x : I) : I := ⟨opp x.h,opp x.l⟩
noncomputable def I.half (x : I) : I := ⟨Nat.shiftRight (Nat.add x.l C) 1,Nat.shiftRight (Nat.add x.h (Nat.add C 1)) 1⟩
noncomputable def I.quart (x : I) := x.half.half
noncomputable def I.inv (x : I) : I :=
  ⟨Nat.add C (Nat.div (Nat.mul S S) (Nat.sub x.h C)),Nat.add C (above (Nat.mul S S) (Nat.sub x.l C))⟩
noncomputable def I.m (x y : I) : I :=
  let p := raw x.l y.l
  let q := raw x.l y.h
  let r := raw x.h y.l
  let t := raw x.h y.h
  ⟨Nat.div (mn (mn p t) (mn q r)) S,above (mx (mx p t) (mx q r)) S⟩
-- A side, squared length, dot product of two radii, inverse, etc.
-- may use nonnegative endpoint order. I.xp permits a signed first interval.
noncomputable def I.pp (x y : I) : I :=
  ⟨Nat.add C (Nat.div (Nat.mul (Nat.sub x.l C) (Nat.sub y.l C)) S),
   Nat.add C (above (Nat.mul (Nat.sub x.h C) (Nat.sub y.h C)) S)⟩
noncomputable def I.xp (x y : I) : I :=
  ⟨lower x.l (if Nat.ble C x.l then y.l else y.h),
   upper x.h (if Nat.ble C x.h then y.h else y.l)⟩
noncomputable def I.pd (x y : I) := x.pp y.inv
noncomputable def I.d (x y : I) := x.xp y.inv
noncomputable def I.mag (x : I) := mx x.h (opp x.l)
noncomputable def I.sq (x : I) : I :=
  let p := mx (mx x.l (opp x.h)) C
  ⟨lower p p, upper x.mag x.mag⟩
noncomputable def I.cut (x y : I) : I := ⟨mx x.l y.l,mn x.h y.h⟩
structure Side where
  r : I
  u : I
  t : I
  w : I
noncomputable def side (r : I) : Side :=
  let u := r.pp r
  let t := one.s u.half
  ⟨r,u,t,one.s (t.pp t)⟩
noncomputable def dot (a b c : Side) := a.t.s (b.t.pp c.t)
noncomputable def gram (a b c : Side) := (b.w.pp c.w).s (dot a b c).sq
noncomputable def grams (a b c : Side) :=
  ((gram a b c).cut (gram b a c)).cut (gram c a b)
noncomputable def isRoot (x z : Nat) : Bool :=
  let y := Nat.mul (Nat.sub x C) S
  Nat.ble (Nat.mul z z) y && Nat.blt y (Nat.mul (Nat.add z 1) (Nat.add z 1))
noncomputable def roots (g : I) (d u : Nat) :=
  Nat.blt C g.l && Nat.ble g.l g.h && isRoot g.l d && isRoot g.h u
-- Alternating atan with exactly the directed steps through degree 31.
noncomputable def series (ll hh : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
 | 0,_,_,_,p => p
 | n+1,k,x,y,p =>
   let u := Nat.div (Nat.mul x ll) S
   let v := above (Nat.mul y hh) S
   let q := Nat.sub (Nat.add p (Nat.div x k)) (above v (Nat.add k 2))
   series ll hh n (Nat.add k 4) (Nat.div (Nat.mul u ll) S) (above (Nat.mul v hh) S) q
noncomputable def small (x y : Nat) (up : Bool) :=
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
noncomputable def red (x y : Nat) (up : Bool) :=
  if Nat.blt y (Nat.add x x) then Nat.sub (if up then 7853981634 else 7853981633)
    (small (Nat.sub y x) (Nat.add x y) (!up))
  else small x y up
noncomputable def atan (x y : Nat) (up : Bool) :=
  if Nat.blt y x then Nat.sub (if up then 15707963268 else 15707963267) (red y x (!up))
  else red x y up
noncomputable def angle (x d u : Nat) :=
  if Nat.ble C x then Nat.sub 15707963267 (atan (Nat.sub x C) d true)
  else Nat.add 15707963267 (atan (Nat.sub C x) (Nat.add u 1) false)
noncomputable def angles (a b c : Side) (d u : Nat) :=
  pack64 (angle (dot a b c).h d u) (pack64 (angle (dot b a c).h d u) (angle (dot c a b).h d u))
end Speed

namespace Speed.F
open Nat

-- Six width-32 cell hulls and nine nodes on one sorted root slab.
-- The 1D bounds themselves are inputs.
noncomputable def node (N i : Nat) := field N 1024 i
noncomputable def cell (D i : Nat) := field D 768 i
noncomputable def union (a b : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k+1 =>
      let x := at64 a k
      let y := at64 b k
      let v := if Nat.beq (Nat.land (Nat.shiftRight 2773 k) 1) 1 then mx x y else mn x y
      Nat.lor (go k) (Nat.shiftLeft v (Nat.mul k 64))
  go 12
noncomputable def fpart (n : Nat) (a b c : Side) :=
  let q := b.u.a c.u
  let m := (iv n 4).m (a.u.s q)
  let r := b.r.pp c.r
  let bot := if Nat.blt m.l C then r.l else r.h
  plus (plus (at64 n 1) (lower (at64 n 2) q.h)) (ratio m.l (Nat.sub bot C))
noncomputable def vx (N V i j k : Nat) :=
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
noncomputable def curvature (x y z : Nat) (a b c : Side) (gi : I) (dl dh wb wd : Nat) :=
  let s := b.u.a c.u
  let ij := (b.r.pp c.r).inv
  let rij := (a.u.pp a.r).inv
  let K := plus (at64 x 0) ((iv x 1).xp s).h
  let K := plus K (dbl (plus (at64 y 9) (at64 z 9)))
  let K := plus K (((iv x 5).s ((iv x 3).xp s)).xp ij).h
  let X := (((iv y 10).xp b.r).s ((iv z 10).xp c.r)).m (b.u.s c.u)
  let K := plus (plus K (dbl ((X.xp rij).xp ij).h)) (at64 x 7)
  let ai := dot a b c
  let bi := (a.r.pp (one.s a.u.quart)).inv
  let b1 := one.s (a.u.pp (pt (Nat.add C 30000000000))).quart
  let pj := ((dot c a b).xp bi).neg
  let pk := ((dot b a c).xp bi).neg
  let h := (ai.xp a.r).xp gi
  let qi := one.s (h.xp a.r)
  let f := b1.xp bi
  let qj := ((((a.r.pp b.t).xp bi).neg).s (pj.m f)).s (pj.m h)
  let qk := ((((a.r.pp c.t).xp bi).neg).s (pk.m f)).s (pk.m h)
  let e := (one.a a.t).inv
  let d := ((one.a a.t).s b.t).s c.t
  let p1 := one.s ((((b.t.a c.t).pp ((one.a a.t).a a.u)).pp e).pp e)
  let da := (d.m ai).neg
  let sq := ((one.s b.t).pp (one.s c.t)).sq.quart
  let q := mn ((qi.a qj).a qk).h
    (plus p1.h (mx C (((a.u.pp (pt (mx C (mn da.h sq.h)))).pp e).pp gi).h))
  let num := plus (upper wb q) (upper wd (plus qi.mag (plus qj.mag qk.mag)))
  let K := plus K (ratioUp num (if Nat.ble C num then dl else dh))
  let step := minus a.r.h a.r.l
  Nat.sub (upper (mx K C) (upper step step)) C
noncomputable def block (N D i p : Nat) : Nat × Side :=
  let wide := Nat.beq i 8
  let b := Nat.land (Nat.shiftRight i p) 1
  let j := Nat.add (Nat.mul p 3) b
  let k := Nat.add (Nat.mul p 2) b
  let c := cell D k
  (if wide then union c (cell D (Nat.add k 1)) else c,
   side ⟨at64 (node N j) 0,at64 (node N (Nat.add j (if wide then 2 else 1))) 0⟩)
noncomputable def bx (N D W B i : Nat) :=
  let (x,a) := block N D i 0
  let (y,b) := block N D i 1
  let (z,c) := block N D i 2
  let g := grams a b c
  let dl := at64 B 0
  let u := at64 B 1
  let dh := mn S (Nat.add u 1)
  let last := if Nat.beq (at64 W 7) 0 then at64 W 5 else at64 W 7
  let wb := Nat.div (Nat.add (at64 W 0) last) 2
  let wd := minus last wb
  let e := curvature x y z a b c g.inv dl dh wb wd
  let f := curvature y z x b c a g.inv dl dh wb wd
  let h := curvature z x y c a b g.inv dl dh wb wd
  Nat.blt (Nat.add C 10000000) g.l && roots g dl u &&
    Nat.beq (Nat.shiftRight B 128) (Nat.add (above (Nat.add e (Nat.add f h)) 8) 1)
noncomputable def vertices (N : Nat) : Nat → Nat → Bool
  | _,0 => true
  | V,n+1 => vx N (field V 384 n) (Nat.mod n 3) (Nat.add 3 (Nat.mod (Nat.div n 3) 3)) (Nat.add 6 (Nat.div n 9)) &&
      vertices N V n
noncomputable def boxes (N D W B : Nat) : Nat → Bool
  | 0 => true
  | n+1 => bx N D W (field B 192 n) n && boxes N D W B n
end Speed.F

namespace Speed.F
open Nat
noncomputable def mask (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
noncomputable def ones (n : Nat) := Nat.div (mask (Nat.mul 96 n)) (mask 96)
noncomputable def high (n : Nat) := Nat.shiftLeft (ones n) 95
noncomputable def col (n x b w : Nat) := Nat.land (Nat.shiftRight x b) (Nat.mul (ones n) (mask w))
noncomputable def ge (n x y : Nat) := Nat.land (high n) (Nat.sub (Nat.add (high n) x) y)
noncomputable def label (n T b : Nat) :=
  Nat.add (Nat.mul 9 (col n T (Nat.add b 4) 4)) (col n T b 4)
noncomputable def keys (n T : Nat) :=
  let a := label n T 48
  let b := label n T 56
  let c := label n T 64
  let k := Nat.add (Nat.shiftLeft a 14) (Nat.add (Nat.shiftLeft b 7) c)
  let next := Nat.lor (Nat.shiftRight k 96) (Nat.shiftLeft 2097151 (Nat.mul 96 (Nat.sub n 1)))
  let ok := Nat.land (ge n b a) (Nat.land (ge n c b) (ge n next (Nat.add k (ones n))))
  let small := Nat.mul (ones n) 7
  let large := Nat.mul (ones n) 8
  let valid := Nat.land (ge n large (col n T 48 4)) (ge n small (col n T 52 4))
  let valid := Nat.land valid (Nat.land (ge n large (col n T 56 4)) (ge n small (col n T 60 4)))
  let valid := Nat.land valid (Nat.land (ge n large (col n T 64 4)) (ge n small (col n T 68 4)))
  Nat.beq (Nat.shiftRight T (Nat.mul 96 n)) 0 && Nat.beq (Nat.land valid ok) (high n)
noncomputable def eqMask (n X j : Nat) :=
  Nat.land (ones n) (Nat.shiftRight (Nat.sub (Nat.shiftLeft (ones n) 8) (Nat.xor X (Nat.mul j (ones n)))) 8)
noncomputable def weigh (n W X : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (weigh n W X k) (Nat.mul (eqMask n X k) (Nat.sub (at64 W k) C))
noncomputable def transfer (d k : Nat) :=
  if Nat.blt k 5 then opp (at64 d (Nat.sub 15 (Nat.mul k 2)))
  else if Nat.beq k 5 then C else at64 d (Nat.sub (Nat.mul 2 k) 6)
noncomputable def gains (n d X : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (gains n d X k) (Nat.mul (eqMask n X k) (transfer d (Nat.add k 1)))
noncomputable def gather (T I R : Nat) : Nat → Nat
 | 0 => 0
 | k+1 =>
   let i := field I 16 k
   let bit := if Nat.blt i 64824 && Nat.beq (field T 96 i) (field R 96 k)
     then Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 i)) else 1
   Nat.lor bit (gather T I R k)
noncomputable def sparse (T M I R : Nat) := Nat.beq (gather T I R 10) M
noncomputable def charge (n W X : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (charge n W X k) (Nat.mul (eqMask n X k)
     (above (Nat.mul 112 (Nat.sub (at64 W k) C)) 100))
structure Axis where
  w : Nat
  d₀ : Nat
  d₁ : Nat
  d₂ : Nat
noncomputable def axis (N W n T j : Nat) : Axis :=
  let b := Nat.add 48 (Nat.mul j 8)
  let u := col n T (Nat.add b 4) 4
  let o := col n T b 4
  let t := o
  let k := Nat.mul j 3
  let adjust := charge n W u 8
  ⟨weigh n W u 8, Nat.sub (gains n (node N k) t 9) adjust,
   Nat.sub (gains n (node N (Nat.add k 1)) t 9) adjust, Nat.sub (gains n (node N (Nat.add k 2)) t 9) adjust⟩
noncomputable def Axis.fee (x : Axis) (i : Nat) := if Nat.beq i 0 then x.d₀ else if Nat.beq i 1 then x.d₁ else x.d₂
structure Shared where
  x : Axis
  y : Axis
  z : Axis
  vec : Nat
  n : Nat
  V : Nat
  B : Nat
noncomputable def shared (N W V B n T : Nat) : Shared :=
  ⟨axis N W n T 0,axis N W n T 1,axis N W n T 2,col n T 0 48,n,V,B⟩
noncomputable def vertexAll (g : Shared) (i : Nat) :=
  let p := field g.V 384 i
  let F := Nat.mul (ones g.n) (at64 p 2)
  let G := Nat.add (g.x.fee (Nat.mod i 3)) (Nat.add (g.y.fee (Nat.mod (Nat.div i 3) 3)) (g.z.fee (Nat.div i 9)))
  let sum := Nat.add (Nat.mul (at64 p 3) g.x.w) (Nat.add (Nat.mul (at64 p 4) g.y.w) (Nat.mul (at64 p 5) g.z.w))
  Nat.add (Nat.mul S (Nat.add F G)) sum
-- One named price vector per vertex. The minimum uses a parallel
-- comparison and a mask selected by expanding the guard bits.
noncomputable def mid (n x y : Nat) :=
  let t := Nat.shiftRight (ge n x y) 95
  Nat.xor x (Nat.land (Nat.xor x y) (Nat.sub (Nat.shiftLeft t 96) t))
noncomputable def cost (g : Shared) (b : Nat) :=
  let loss := at64 g.B (Nat.add 2 (Nat.mul 3 b))
  Nat.mul S (Nat.add g.vec (Nat.mul (ones g.n) (Nat.add (Nat.sub (Nat.mul 4 C) 68719476736) loss)))
-- Start
noncomputable def v0 (g : Shared) := vertexAll g 0
noncomputable def v1 (g : Shared) := vertexAll g 1
noncomputable def v2 (g : Shared) := vertexAll g 2
noncomputable def v3 (g : Shared) := vertexAll g 3
noncomputable def v4 (g : Shared) := vertexAll g 4
noncomputable def v5 (g : Shared) := vertexAll g 5
noncomputable def v6 (g : Shared) := vertexAll g 6
noncomputable def v7 (g : Shared) := vertexAll g 7
noncomputable def v8 (g : Shared) := vertexAll g 8
noncomputable def v9 (g : Shared) := vertexAll g 9
noncomputable def v10 (g : Shared) := vertexAll g 10
noncomputable def v11 (g : Shared) := vertexAll g 11
noncomputable def v12 (g : Shared) := vertexAll g 12
noncomputable def v13 (g : Shared) := vertexAll g 13
noncomputable def v14 (g : Shared) := vertexAll g 14
noncomputable def v15 (g : Shared) := vertexAll g 15
noncomputable def v16 (g : Shared) := vertexAll g 16
noncomputable def v17 (g : Shared) := vertexAll g 17
noncomputable def v18 (g : Shared) := vertexAll g 18
noncomputable def v19 (g : Shared) := vertexAll g 19
noncomputable def v20 (g : Shared) := vertexAll g 20
noncomputable def v21 (g : Shared) := vertexAll g 21
noncomputable def v22 (g : Shared) := vertexAll g 22
noncomputable def v23 (g : Shared) := vertexAll g 23
noncomputable def v24 (g : Shared) := vertexAll g 24
noncomputable def v25 (g : Shared) := vertexAll g 25
noncomputable def v26 (g : Shared) := vertexAll g 26
noncomputable def ok0 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v0 g) (cost g 0)) (ge g.n (v1 g) (cost g 0))) (Nat.land (ge g.n (v3 g) (cost g 0)) (ge g.n (v4 g) (cost g 0)))) (Nat.land (Nat.land (ge g.n (v9 g) (cost g 0)) (ge g.n (v10 g) (cost g 0))) (Nat.land (ge g.n (v12 g) (cost g 0)) (ge g.n (v13 g) (cost g 0)))))
noncomputable def ok1 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v1 g) (cost g 1)) (ge g.n (v2 g) (cost g 1))) (Nat.land (ge g.n (v4 g) (cost g 1)) (ge g.n (v5 g) (cost g 1)))) (Nat.land (Nat.land (ge g.n (v10 g) (cost g 1)) (ge g.n (v11 g) (cost g 1))) (Nat.land (ge g.n (v13 g) (cost g 1)) (ge g.n (v14 g) (cost g 1)))))
noncomputable def ok2 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v3 g) (cost g 2)) (ge g.n (v4 g) (cost g 2))) (Nat.land (ge g.n (v6 g) (cost g 2)) (ge g.n (v7 g) (cost g 2)))) (Nat.land (Nat.land (ge g.n (v12 g) (cost g 2)) (ge g.n (v13 g) (cost g 2))) (Nat.land (ge g.n (v15 g) (cost g 2)) (ge g.n (v16 g) (cost g 2)))))
noncomputable def ok3 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v4 g) (cost g 3)) (ge g.n (v5 g) (cost g 3))) (Nat.land (ge g.n (v7 g) (cost g 3)) (ge g.n (v8 g) (cost g 3)))) (Nat.land (Nat.land (ge g.n (v13 g) (cost g 3)) (ge g.n (v14 g) (cost g 3))) (Nat.land (ge g.n (v16 g) (cost g 3)) (ge g.n (v17 g) (cost g 3)))))
noncomputable def ok4 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v9 g) (cost g 4)) (ge g.n (v10 g) (cost g 4))) (Nat.land (ge g.n (v12 g) (cost g 4)) (ge g.n (v13 g) (cost g 4)))) (Nat.land (Nat.land (ge g.n (v18 g) (cost g 4)) (ge g.n (v19 g) (cost g 4))) (Nat.land (ge g.n (v21 g) (cost g 4)) (ge g.n (v22 g) (cost g 4)))))
noncomputable def ok5 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v10 g) (cost g 5)) (ge g.n (v11 g) (cost g 5))) (Nat.land (ge g.n (v13 g) (cost g 5)) (ge g.n (v14 g) (cost g 5)))) (Nat.land (Nat.land (ge g.n (v19 g) (cost g 5)) (ge g.n (v20 g) (cost g 5))) (Nat.land (ge g.n (v22 g) (cost g 5)) (ge g.n (v23 g) (cost g 5)))))
noncomputable def ok6 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v12 g) (cost g 6)) (ge g.n (v13 g) (cost g 6))) (Nat.land (ge g.n (v15 g) (cost g 6)) (ge g.n (v16 g) (cost g 6)))) (Nat.land (Nat.land (ge g.n (v21 g) (cost g 6)) (ge g.n (v22 g) (cost g 6))) (Nat.land (ge g.n (v24 g) (cost g 6)) (ge g.n (v25 g) (cost g 6)))))
noncomputable def ok7 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v13 g) (cost g 7)) (ge g.n (v14 g) (cost g 7))) (Nat.land (ge g.n (v16 g) (cost g 7)) (ge g.n (v17 g) (cost g 7)))) (Nat.land (Nat.land (ge g.n (v22 g) (cost g 7)) (ge g.n (v23 g) (cost g 7))) (Nat.land (ge g.n (v25 g) (cost g 7)) (ge g.n (v26 g) (cost g 7)))))
noncomputable def ok8 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v0 g) (cost g 8)) (ge g.n (v2 g) (cost g 8))) (Nat.land (ge g.n (v6 g) (cost g 8)) (ge g.n (v8 g) (cost g 8)))) (Nat.land (Nat.land (ge g.n (v18 g) (cost g 8)) (ge g.n (v20 g) (cost g 8))) (Nat.land (ge g.n (v24 g) (cost g 8)) (ge g.n (v26 g) (cost g 8)))))
noncomputable def sparsePass (g : Shared) := Nat.beq (high g.n) (Nat.land (Nat.land (Nat.land (ok0 g) (ok1 g)) (Nat.land (ok2 g) (ok3 g))) (Nat.land (Nat.land (ok4 g) (ok5 g)) (Nat.land (ok6 g) (ok7 g))))
end Speed.F

namespace Fix
open Speed
structure J where
  i : Speed.I
  ok : Bool
noncomputable def exactI (x : Nat) : J := ⟨pt x,true⟩
noncomputable def input (x : I) : J := ⟨x,true⟩
noncomputable def oneI := exactI Speed.unit
noncomputable def J.a (x y : J) := mk (x.i.a y.i) (x.ok && y.ok && Nat.blt 0 (plus x.i.l y.i.l))
noncomputable def J.s (x y : J) := mk (x.i.s y.i) (x.ok && y.ok && Nat.blt 0 (minus x.i.l y.i.h))
noncomputable def J.neg (x : J) := mk x.i.neg (x.ok && Nat.blt 0 (opp x.i.h))
noncomputable def J.half (x : J) := mk x.i.half x.ok
noncomputable def J.quart (x : J) := x.half.half
noncomputable def J.inv (x : J) := mk x.i.inv (x.ok && Nat.blt C x.i.l)
noncomputable def J.pp (x y : J) := mk (x.i.pp y.i) (x.ok && y.ok && Nat.ble C x.i.l && Nat.ble C y.i.l)
noncomputable def J.xp (x y : J) := mk (x.i.xp y.i)
  (x.ok && y.ok && Nat.ble C y.i.l &&
   Nat.blt 0 (raw x.i.l (if Nat.ble C x.i.l then y.i.l else y.i.h)))
noncomputable def J.cut (x y : J) := mk (x.i.cut y.i) (x.ok && y.ok)
noncomputable def J.sq (x : J) := mk x.i.sq (x.ok && Nat.blt 0 (opp x.i.h) && Nat.blt 0 (raw
  (mx (mx x.i.l (opp x.i.h)) C) (mx (mx x.i.l (opp x.i.h)) C)))
noncomputable def J.m (x y : J) := mk (x.i.m y.i) (x.ok && y.ok &&
  Nat.blt 0 (raw x.i.l y.i.l) && Nat.blt 0 (raw x.i.l y.i.h) &&
  Nat.blt 0 (raw x.i.h y.i.l) && Nat.blt 0 (raw x.i.h y.i.h))
structure Side where
  r : J
  u : J
  t : J
  w : J
noncomputable def side (r : J) : Side :=
  let u := r.pp r
  let t := oneI.s u.half
  ⟨r,u,t,oneI.s (t.pp t)⟩
noncomputable def dot (a b c : Side) := a.t.s (b.t.pp c.t)
noncomputable def gram (a b c : Side) := (b.w.pp c.w).s (dot a b c).sq
noncomputable def grams (a b c : Side) := ((gram a b c).cut (gram b a c)).cut (gram c a b)
structure Mark where
  code : Nat
  ok : Bool
noncomputable def lit (n : Nat) : Mark := ⟨n,true⟩
noncomputable def Mark.sum (x y : Mark) := mk (plus x.code y.code)
  (x.ok && y.ok && Nat.blt 0 (plus x.code y.code))
noncomputable def scaleDown (x : Nat) (y : J) : Mark := ⟨lower x y.i.h,
  y.ok && Nat.ble x C && Nat.blt 0 (raw x y.i.h)⟩
noncomputable def bot (x y : J) := if Nat.blt x.i.l C then y.i.l else y.i.h
noncomputable def quotDown (x y : J) : Mark :=
  let q := ratio x.i.l (Nat.sub (bot x y) C)
  ⟨q,x.ok && y.ok && Nat.blt C y.i.l && Nat.blt 0 q⟩
noncomputable def part (n : Nat) (a b c : Side) : Mark :=
  let s := b.u.a c.u
  let m := (input (iv n 4)).m (a.u.s s)
  ((lit (at64 n 1)).sum (scaleDown (at64 n 2) s)).sum (quotDown m (b.r.pp c.r))
noncomputable def corner (n : Nat) := side (exactI (at64 n 0))
noncomputable def acode (a b c : Side) (d u n : Nat) :=
  let z := dot a b c
  z.ok && Nat.ble n (Speed.angle z.i.h d u)
noncomputable def fcode (n l m : Nat) :=
  let a := corner n
  let b := corner l
  let c := corner m
  (part n a b c).sum ((part l b a c).sum (part m c a b))
noncomputable def checkV (n l m V : Nat) :=
  let a := corner n
  let b := corner l
  let c := corner m
  let g := gram a b c
  let d := at64 V 0
  let u := at64 V 1
  let f := fcode n l m
  (g.ok && roots g.i d u && Nat.blt 0 d) &&
  (f.ok && Nat.ble (at64 V 2) f.code) &&
  (acode a b c d u (at64 V 3) && acode b a c d u (at64 V 4) && acode c a b d u (at64 V 5))
noncomputable def J.top (x : J) : Mark := ⟨x.i.h, x.ok⟩
noncomputable def J.mag (x : J) : Mark := ⟨x.i.mag, x.ok⟩
noncomputable def Mark.add (x y : Mark) := mk (plus x.code y.code) (x.ok && y.ok)
noncomputable def Mark.twice (x : Mark) := x.add x
noncomputable def Mark.inf (x y : Mark) := mk (mn x.code y.code) (x.ok && y.ok)
noncomputable def Mark.cut (x : Mark) (n : Nat) := mk (mx n x.code) x.ok
noncomputable def Mark.clip (x : Mark) := x.cut C
noncomputable def coeff (n t : Nat) := input (iv n t)
noncomputable def algebra (x y z : Nat) (a b c : Side) : Mark :=
  let s := b.u.a c.u
  let ij := (b.r.pp c.r).inv
  let rij := (a.u.pp a.r).inv
  let K := (lit (at64 x 0)).add ((coeff x 1).xp s).top
  let K := K.add ((lit (at64 y 9)).add (lit (at64 z 9))).twice
  let K := K.add (((coeff x 5).s ((coeff x 3).xp s)).xp ij).top
  let X := (((coeff y 10).xp b.r).s ((coeff z 10).xp c.r)).m (b.u.s c.u)
  (K.add ((X.xp rij).xp ij).top.twice).add (lit (at64 x 7))
noncomputable def bi (A : Side) := (A.r.pp (oneI.s A.u.quart)).inv
noncomputable def b1 (A : Side) := oneI.s (A.u.pp (exactI (Nat.add C 30000000000))).quart
noncomputable def pj (A B D : Side) := ((dot D A B).xp (bi A)).neg
noncomputable def hi (A B D : Side) (G : J) := ((dot A B D).xp A.r).xp G
noncomputable def own (A : Side) (H : J) := oneI.s (H.xp A.r)
noncomputable def off (A B D : Side) (H : J) :=
  let f := (b1 A).xp (bi A)
  let t := pj A B D
  ((((A.r.pp B.t).xp (bi A)).neg).s (t.m f)).s (t.m H)
noncomputable def qsHi (A B D : Side) (G : J) : Mark :=
  let H := hi A B D G
  (((own A H).a (off A B D H)).a (off A D B H)).top
noncomputable def magHi (A B D : Side) (G : J) : Mark :=
  let H := hi A B D G
  (own A H).mag.add ((off A B D H).mag.add (off A D B H).mag)
noncomputable def base1 (A B D : Side) :=
  let e := (oneI.a A.t).inv
  oneI.s ((((B.t.a D.t).pp ((oneI.a A.t).a A.u)).pp e).pp e)
noncomputable def corr1 (A B D : Side) :=
  let d := ((oneI.a A.t).s B.t).s D.t
  (d.m (dot A B D)).neg
noncomputable def corr2 (B D : Side) :=
  ((oneI.s B.t).pp (oneI.s D.t)).sq.quart
noncomputable def extra (A : Side) (G : J) (n : Nat) :=
  (((A.u.pp (exactI n)).pp (oneI.a A.t).inv).pp G).top.clip
noncomputable def Mark.enable (p : Mark) (f : Bool) := mk p.code (f && p.ok)
noncomputable def corr (A B D : Side) (G : J) : Mark :=
  let m := ((corr1 A B D).top.inf (corr2 B D).top).clip
  (base1 A B D).top.add ((extra A G m.code).enable m.ok)
noncomputable def denom (n d u : Nat) := if Nat.ble C n then d else u
noncomputable def Mark.divide (m : Mark) (d u : Nat) : Mark :=
  let b := denom m.code d u
  ⟨ratioUp m.code b,m.ok && Nat.blt 0 (opp m.code) && Nat.blt 0 (ratio (opp m.code) b)⟩
noncomputable def axnum (m e : Nat) (q o : Mark) :=
  Mark.add ⟨upper m q.code,q.ok⟩ ⟨upper e o.code,o.ok⟩
noncomputable def K (x y z : Nat) (A B D : Side) (G : J) (d u m e : Nat) :=
  let q := (qsHi A B D G).inf (corr A B D G)
  let a := magHi A B D G
  let num : Mark := axnum m e q a
  (algebra x y z A B D).add (num.divide d (mn Speed.S (u+1)))
noncomputable def loss (A : Side) (p : Mark) :=
  let step := minus A.r.i.h A.r.i.l
  Nat.sub (upper (mx p.code C) (upper step step)) C
noncomputable def total (a b c : Nat) := Nat.add (above (Nat.add a (Nat.add b c)) 8) 1
structure Block where
  cell : Nat
  a : Side
structure Slab where
  x : Block
  y : Block
  z : Block
  d : Nat
  u : Nat
  wb : Nat
  wd : Nat
  L : Nat
namespace Slab
variable (s : Slab)
noncomputable def G := grams s.x.a s.y.a s.z.a
noncomputable def term (x y z : Block) :=
  K x.cell y.cell z.cell x.a y.a z.a s.G.inv s.d s.u s.wb s.wd
noncomputable def p := s.term s.x s.y s.z
noncomputable def q := s.term s.y s.z s.x
noncomputable def r := s.term s.z s.x s.y
noncomputable def geometry :=
  (s.G.ok && roots s.G.i s.d s.u && Nat.blt 0 s.d) &&
  (s.p.ok && s.q.ok && s.r.ok) &&
  Nat.ble (total (loss s.x.a s.p) (loss s.y.a s.q) (loss s.z.a s.r)) s.L
end Slab
end Fix
namespace Lanes
open Speed
noncomputable def wt (W u : Nat) := at64 W u - C
noncomputable def adj (W u : Nat) := above (112*wt W u) 100
noncomputable def trg (N u : Nat) := Speed.F.transfer N (u+1)
noncomputable def base (j : Nat) := Nat.add 48 (Nat.mul j 8)
noncomputable def pos (N j k : Nat) := F.node N (Nat.add (Nat.mul j 3) k)
noncomputable def bias (folded : Bool) : Nat := if folded then 0 else 68719476736
noncomputable def toAxis (z : Pilot.F.Axis) : F.Axis := ⟨z.w,z.d₀,z.d₁,z.d₂⟩
noncomputable def axis (folded : Bool) (N W n T j : Nat) :=
  if folded then toAxis (Pilot.F.axis N W n T j) else F.axis N W n T j
noncomputable def shared (folded : Bool) (N W V B n T : Nat) : F.Shared :=
  ⟨axis folded N W n T 0,axis folded N W n T 1,axis folded N W n T 2,F.col n T 0 48,n,V,B⟩
noncomputable def cost (folded : Bool) (g : F.Shared) (b : Nat) :=
  let loss := at64 g.B (Nat.add 2 (Nat.mul 3 b))
  Nat.mul Speed.S (Nat.add g.vec (Nat.mul (F.ones g.n)
    (Nat.add (Nat.sub (Nat.mul 4 C) (bias folded)) loss)))
noncomputable def tier (i : Nat) := i%3
noncomputable def mid (i : Nat) := i/3%3
noncomputable def top (i : Nat) := i/9
noncomputable def pt (V i : Nat) := field V 384 i
noncomputable def penalty (B b : Nat) := at64 B (2+3*b)
noncomputable def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => every p k && p k
noncomputable def roomWord (v : Nat) :=
  Nat.blt (at64 v 2) (2^59) && Nat.blt (at64 v 3) (2^42) &&
  Nat.blt (at64 v 4) (2^42) && Nat.blt (at64 v 5) (2^42)
noncomputable def roomBook (f : Bool) (N W : Nat) :=
  every (fun u => Nat.blt (wt W u) (2^42) && Nat.ble (adj W u) (2^44)) (if f then 6 else 8) &&
    every (fun k => every (fun t =>
      let a := if f then F.transfer (F.node N k) t else trg (F.node N k) t
      Nat.ble (2^44) a && Nat.blt a (2^59)) (if f then 11 else 9)) 9
noncomputable def validBits (f : Bool) (n T j : Nat) :=
  let lo := if f then 5 else 8
  let hi := if f then 5 else 7
  Nat.land (F.ge n (Nat.mul (F.ones n) lo) (F.col n T (base j) 4))
    (F.ge n (Nat.mul (F.ones n) hi) (F.col n T (Nat.add (base j) 4) 4))
noncomputable def header (f : Bool) (N W n T : Nat) :=
  roomBook f N W && every (fun j => Nat.beq (validBits f n T j) (F.high n)) 3
noncomputable def ge (f : Bool) (g : F.Shared) (i b : Nat) :=
  F.ge g.n (F.vertexAll g i) (cost f g b)
noncomputable def gather (n T I R : Nat) : Nat → Nat
 | 0 => 0
 | k+1 =>
   let i := field I 16 k
   let bit := if Nat.blt i n && Nat.beq (field T 96 i) (field R 96 k)
     then Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 i)) else 1
   Nat.lor bit (gather n T I R k)
noncomputable def routeOK (n T g m R I : Nat) := Nat.beq (Nat.xor (F.high n) g) (gather n T I R m)
noncomputable def ix (x y z : Nat) := x+3*y+9*z
noncomputable def lowerIndex (b j : Nat) := if Nat.beq b 8 then 0 else Nat.land (Nat.shiftRight b j) 1
noncomputable def upperIndex (b j : Nat) := if Nat.beq b 8 then 2 else Nat.add (lowerIndex b j) 1
noncomputable def pair (b j : Nat) (f : Nat → Nat) := Nat.land (f (lowerIndex b j)) (f (upperIndex b j))
noncomputable def pass (f : Bool) (g : F.Shared) (b : Nat) :=
  pair b 2 fun z => pair b 1 fun y => pair b 0 fun x => ge f g (ix x y z) b
noncomputable def vCheck (N V i : Nat) :=
  let v := pt V i
  roomWord v && Fix.checkV (pos N 0 (tier i)) (pos N 1 (mid i)) (pos N 2 (top i)) v
noncomputable def vAll (N V : Nat) := every (vCheck N V) 27
noncomputable def center (f : Bool) (W : Nat) :=
  Nat.div (Nat.add (at64 W 0) (at64 W (if f then 5 else 7))) 2
noncomputable def radius (f : Bool) (W : Nat) :=
  minus (at64 W (if f then 5 else 7)) (center f W)
noncomputable def near (m d u : Nat) :=
  Nat.ble (Nat.add (Nat.add C C) u) (Nat.add m d) && Nat.ble m (Nat.add u d)
noncomputable def bank (f : Bool) (W : Nat) :=
  let m := center f W
  let d := radius f W
  Nat.ble C m && Nat.ble C d &&
    every (fun u => near m d (wt W u)) (if f then 6 else 8)
noncomputable def strip (N D b j : Nat) : Fix.Block :=
  let ix := Nat.add (Nat.mul 2 j) (lowerIndex b j)
  let c := F.cell D ix
  let L := at64 (pos N j (lowerIndex b j)) 0
  let U := at64 (pos N j (upperIndex b j)) 0
  ⟨if Nat.beq b 8 then F.union c (F.cell D (Nat.add ix 1)) else c,Fix.side (Fix.input ⟨L,U⟩)⟩
noncomputable def slab (f : Bool) (N D W B b : Nat) : Fix.Slab :=
  ⟨strip N D b 0,strip N D b 1,strip N D b 2,at64 B (3*b),at64 B (3*b+1),
    center f W,radius f W,penalty B b⟩
noncomputable def lossCheck (f : Bool) (N D W B b : Nat) :=
  Nat.blt (penalty B b) (2^59) && (slab f N D W B b).geometry
noncomputable def shareLoss (lo hi L H a b : Nat) :=
  Nat.ble L lo && Nat.ble lo hi && Nat.ble hi H &&
  Nat.ble (Nat.mul (Nat.mul (Nat.sub hi lo) (Nat.sub hi lo)) b)
    (Nat.mul (Nat.mul (Nat.sub H L) (Nat.sub H L)) a)
noncomputable def share (N B b j : Nat) :=
  shareLoss (at64 (pos N j (lowerIndex b j)) 0) (at64 (pos N j (upperIndex b j)) 0)
    (at64 (pos N j 0) 0) (at64 (pos N j 2) 0) (penalty B b) (penalty B 8)
noncomputable def borrow (N B b : Nat) :=
  Nat.blt 0 (penalty B 8) && Nat.blt (penalty B b) (2^59) && every (share N B b) 3
structure Tile where
  N : Nat
  D : Nat
  V : Nat
  B : Nat
noncomputable def verdict (f : Bool) (W : Nat) (a : Tile) (b n T : Nat) :=
  pass f (shared f a.N W a.V a.B n T) b
noncomputable def proper (a t : Tile) (b : Nat) :=
  every (fun j => Nat.ble (at64 (pos t.N j 0) 0) (at64 (pos a.N j (lowerIndex b j)) 0) &&
    Nat.ble (at64 (pos a.N j (upperIndex b j)) 0) (at64 (pos t.N j 2) 0)) 3
noncomputable def outside (G P : Fix.J) :=
  G.ok && P.ok && Nat.ble C P.i.l &&
  Nat.blt (Nat.mul 1143900 (Nat.sub G.i.h C)) (Nat.mul 714025 (Nat.sub P.i.l C))
noncomputable def tooBig (q : Fix.Side) := Nat.blt 288230384651711744 q.r.i.l
noncomputable def skip (a : Tile) (b : Nat) :=
  let x := (strip a.N a.D b 0).a
  let y := (strip a.N a.D b 1).a
  let z := (strip a.N a.D b 2).a
  (tooBig x && tooBig y && tooBig z) ||
    outside (Fix.grams x y z) ((x.u.pp y.u).pp z.u)
structure Grid where
  size : Nat
  ends : Nat
namespace Grid
variable (g : Grid)
noncomputable def addr (i : Nat) := at64 g.ends i
noncomputable def binds (a : Tile) (j i : Nat) :=
  Nat.ble (at64 (pos a.N j 0) 0) (g.addr i) &&
    Nat.ble (g.addr (Nat.add i 1)) (at64 (pos a.N j 2) 0)
end Grid
end Lanes
namespace Axes
open Speed Lanes
structure Segment where
  k : Nat
  a : Tile
  b : Nat
  j : Nat
namespace Segment
noncomputable def mid (N D b j : Nat) := (Lanes.strip N D b j).cell
noncomputable def left (t : Segment) := Lanes.pos t.a.N t.j (lowerIndex t.b t.j)
noncomputable def right (t : Segment) := Lanes.pos t.a.N t.j (upperIndex t.b t.j)
noncomputable def cell (t : Segment) := mid t.a.N t.a.D t.b t.j
noncomputable def same (t v : Segment) :=
  Nat.beq t.k v.k && Nat.beq t.left v.left && Nat.beq t.right v.right && Nat.beq t.cell v.cell
end Segment
end Axes
namespace Trial
open Speed Lanes Axes
structure Unit where
  a : Tile
  n : Nat
  T : Nat
  I : Nat
  coord : Nat
  seg : Nat
  dest : Nat
  split : Bool
  reject : Bool
noncomputable def Unit.cell (t : Unit) (j : Nat) := at64 t.coord j
noncomputable def Unit.to (t : Unit) (b : Nat) := at64 t.dest b
noncomputable def Unit.idx (t : Unit) (b j : Nat) := at64 t.seg (3*b+j)
noncomputable def Unit.onBoxes (t : Unit) (q : Nat → Bool) :=
  if t.reject then skip t.a 8 else if t.split then every q 8 else q 8
structure Tape where
  count : Nat
  atId : Nat → Unit
  pool : Nat → Segment
  dim : Nat
  g : Grid
  W : Nat
  f : Bool
namespace Tape
variable (d : Tape)
noncomputable def found (t : Unit) (b j : Nat) :=
  let k := t.idx b j
  Nat.blt k d.dim && Segment.same ⟨t.cell j,t.a,b,j⟩ (d.pool k)
noncomputable def lookup (i : Nat) :=
  let t := d.atId i
  t.onBoxes (fun b => every (fun j => d.found t b j) 3)
noncomputable def geometry (i : Nat) :=
  let t := d.atId i
  t.reject || vAll t.a.N t.a.V
noncomputable def labels (i : Nat) :=
  let t := d.atId i
  t.reject || (header d.f t.a.N d.W t.n t.T && bank d.f d.W)
noncomputable def send (i b : Nat) :=
  let t := d.atId i
  let k := t.to b
  let y := verdict d.f d.W t.a b t.n t.T
  if Nat.beq k 0 then Nat.beq y (F.high t.n) else
    let a := d.atId (k-1)
    Nat.ble k i && Nat.beq a.coord t.coord && proper t.a a.a b &&
      routeOK t.n t.T y a.n a.T a.I
noncomputable def costs (i : Nat) := (d.atId i).onBoxes (d.send i)
noncomputable def above (i : Nat) :=
  let t := d.atId i
  !t.split || every (fun j => d.found t 8 j) 3
noncomputable def use (mask : Nat → Nat) (i b : Nat) :=
  (d.atId i).split && (mask i).testBit b
noncomputable def charge (mask : Nat → Nat) (i : Nat) :=
  let t := d.atId i
  let direct := lossCheck d.f t.a.N t.a.D d.W t.a.B
  (t.reject || direct 8) &&
    (!t.split || every (fun b => if d.use mask i b then borrow t.a.N t.a.B b else direct b) 8)
noncomputable def gridOK (i n T ix : Nat) :=
  let t := d.atId i
  Nat.blt i d.count && Nat.beq t.coord ix && Nat.beq t.n n && Nat.beq t.T T &&
    every (fun j => d.g.binds t.a j (at64 ix j) && Nat.blt (at64 ix j) d.g.size) 3
noncomputable def rowOK (mask : Nat → Nat) (i : Nat) :=
  d.lookup i && d.above i && d.geometry i && d.charge mask i && d.labels i && d.costs i
noncomputable def verify (mask : Nat → Nat) :=
  every d.lookup d.count && every d.above d.count && every d.geometry d.count &&
    every (d.charge mask) d.count && every d.labels d.count && every d.costs d.count
noncomputable def target (T a i j k : Nat) :=
  let v := (d.atId a).coord
  d.gridOK a (if d.f then 8436 else 64824) T v && Nat.beq (at64 v 0) i &&
    Nat.beq (at64 v 1) j && Nat.beq (at64 v 2) k
end Tape
noncomputable def Receipt (g : Grid) (W T : Nat) (f : Bool) (pool : Nat → Segment) (dim i j k : Nat) :=
  ∃ (count : Nat) (data : Nat → Unit) (mask : Nat → Nat) (id : Nat),
    let t := Tape.mk count data pool dim g W f
    t.verify mask = true ∧ t.target T id i j k = true
end Trial
end G16
end
