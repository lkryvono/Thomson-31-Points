module
public import T31.Loss

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Speed.F
open Nat
def mask (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def ones (n : Nat) := Nat.div (mask (Nat.mul 96 n)) (mask 96)
def high (n : Nat) := Nat.shiftLeft (ones n) 95
def col (n x b w : Nat) := Nat.land (Nat.shiftRight x b) (Nat.mul (ones n) (mask w))
def ge (n x y : Nat) := Nat.land (high n) (Nat.sub (Nat.add (high n) x) y)
def label (n T b : Nat) :=
  Nat.add (Nat.mul 9 (col n T (Nat.add b 4) 4)) (col n T b 4)
def keys (n T : Nat) :=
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
def eqMask (n X j : Nat) :=
  Nat.land (ones n) (Nat.shiftRight (Nat.sub (Nat.shiftLeft (ones n) 8) (Nat.xor X (Nat.mul j (ones n)))) 8)
def weigh (n W X : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (weigh n W X k) (Nat.mul (eqMask n X k) (Nat.sub (at64 W k) C))
def transfer (d k : Nat) :=
  if Nat.blt k 5 then opp (at64 d (Nat.sub 15 (Nat.mul k 2)))
  else if Nat.beq k 5 then C else at64 d (Nat.sub (Nat.mul 2 k) 6)
def gains (n d X : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (gains n d X k) (Nat.mul (eqMask n X k) (transfer d (Nat.add k 1)))
def gather (T I R : Nat) : Nat → Nat
 | 0 => 0
 | k+1 =>
   let i := field I 16 k
   let bit := if Nat.blt i 64824 && Nat.beq (field T 96 i) (field R 96 k)
     then Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 i)) else 1
   Nat.lor bit (gather T I R k)
def sparse (T M I R : Nat) := Nat.beq (gather T I R 10) M
def charge (n W X : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (charge n W X k) (Nat.mul (eqMask n X k)
     (above (Nat.mul 112 (Nat.sub (at64 W k) C)) 100))
structure Axis where
  w : Nat
  d₀ : Nat
  d₁ : Nat
  d₂ : Nat
def axis (N W n T j : Nat) : Axis :=
  let b := Nat.add 48 (Nat.mul j 8)
  let u := col n T (Nat.add b 4) 4
  let o := col n T b 4
  let t := o
  let k := Nat.mul j 3
  let adjust := charge n W u 8
  ⟨weigh n W u 8, Nat.sub (gains n (node N k) t 9) adjust,
   Nat.sub (gains n (node N (Nat.add k 1)) t 9) adjust, Nat.sub (gains n (node N (Nat.add k 2)) t 9) adjust⟩
def Axis.fee (x : Axis) (i : Nat) := if Nat.beq i 0 then x.d₀ else if Nat.beq i 1 then x.d₁ else x.d₂
structure Shared where
  x : Axis
  y : Axis
  z : Axis
  vec : Nat
  n : Nat
  V : Nat
  B : Nat
def shared (N W V B n T : Nat) : Shared :=
  ⟨axis N W n T 0,axis N W n T 1,axis N W n T 2,col n T 0 48,n,V,B⟩
def vertexAll (g : Shared) (i : Nat) :=
  let p := field g.V 384 i
  let F := Nat.mul (ones g.n) (at64 p 2)
  let G := Nat.add (g.x.fee (Nat.mod i 3)) (Nat.add (g.y.fee (Nat.mod (Nat.div i 3) 3)) (g.z.fee (Nat.div i 9)))
  let sum := Nat.add (Nat.mul (at64 p 3) g.x.w) (Nat.add (Nat.mul (at64 p 4) g.y.w) (Nat.mul (at64 p 5) g.z.w))
  Nat.add (Nat.mul S (Nat.add F G)) sum
-- One named price vector per vertex. The minimum uses a parallel
-- comparison and a mask selected by expanding the guard bits.
def mid (n x y : Nat) :=
  let t := Nat.shiftRight (ge n x y) 95
  Nat.xor x (Nat.land (Nat.xor x y) (Nat.sub (Nat.shiftLeft t 96) t))
def cost (g : Shared) (b : Nat) :=
  let loss := at64 g.B (Nat.add 2 (Nat.mul 3 b))
  Nat.mul S (Nat.add g.vec (Nat.mul (ones g.n) (Nat.add (Nat.sub (Nat.mul 4 C) 68719476736) loss)))
-- Start
def v0 (g : Shared) := vertexAll g 0
def v1 (g : Shared) := vertexAll g 1
def v2 (g : Shared) := vertexAll g 2
def v3 (g : Shared) := vertexAll g 3
def v4 (g : Shared) := vertexAll g 4
def v5 (g : Shared) := vertexAll g 5
def v6 (g : Shared) := vertexAll g 6
def v7 (g : Shared) := vertexAll g 7
def v8 (g : Shared) := vertexAll g 8
def v9 (g : Shared) := vertexAll g 9
def v10 (g : Shared) := vertexAll g 10
def v11 (g : Shared) := vertexAll g 11
def v12 (g : Shared) := vertexAll g 12
def v13 (g : Shared) := vertexAll g 13
def v14 (g : Shared) := vertexAll g 14
def v15 (g : Shared) := vertexAll g 15
def v16 (g : Shared) := vertexAll g 16
def v17 (g : Shared) := vertexAll g 17
def v18 (g : Shared) := vertexAll g 18
def v19 (g : Shared) := vertexAll g 19
def v20 (g : Shared) := vertexAll g 20
def v21 (g : Shared) := vertexAll g 21
def v22 (g : Shared) := vertexAll g 22
def v23 (g : Shared) := vertexAll g 23
def v24 (g : Shared) := vertexAll g 24
def v25 (g : Shared) := vertexAll g 25
def v26 (g : Shared) := vertexAll g 26
def ok0 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v0 g) (cost g 0)) (ge g.n (v1 g) (cost g 0))) (Nat.land (ge g.n (v3 g) (cost g 0)) (ge g.n (v4 g) (cost g 0)))) (Nat.land (Nat.land (ge g.n (v9 g) (cost g 0)) (ge g.n (v10 g) (cost g 0))) (Nat.land (ge g.n (v12 g) (cost g 0)) (ge g.n (v13 g) (cost g 0)))))
def ok1 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v1 g) (cost g 1)) (ge g.n (v2 g) (cost g 1))) (Nat.land (ge g.n (v4 g) (cost g 1)) (ge g.n (v5 g) (cost g 1)))) (Nat.land (Nat.land (ge g.n (v10 g) (cost g 1)) (ge g.n (v11 g) (cost g 1))) (Nat.land (ge g.n (v13 g) (cost g 1)) (ge g.n (v14 g) (cost g 1)))))
def ok2 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v3 g) (cost g 2)) (ge g.n (v4 g) (cost g 2))) (Nat.land (ge g.n (v6 g) (cost g 2)) (ge g.n (v7 g) (cost g 2)))) (Nat.land (Nat.land (ge g.n (v12 g) (cost g 2)) (ge g.n (v13 g) (cost g 2))) (Nat.land (ge g.n (v15 g) (cost g 2)) (ge g.n (v16 g) (cost g 2)))))
def ok3 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v4 g) (cost g 3)) (ge g.n (v5 g) (cost g 3))) (Nat.land (ge g.n (v7 g) (cost g 3)) (ge g.n (v8 g) (cost g 3)))) (Nat.land (Nat.land (ge g.n (v13 g) (cost g 3)) (ge g.n (v14 g) (cost g 3))) (Nat.land (ge g.n (v16 g) (cost g 3)) (ge g.n (v17 g) (cost g 3)))))
def ok4 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v9 g) (cost g 4)) (ge g.n (v10 g) (cost g 4))) (Nat.land (ge g.n (v12 g) (cost g 4)) (ge g.n (v13 g) (cost g 4)))) (Nat.land (Nat.land (ge g.n (v18 g) (cost g 4)) (ge g.n (v19 g) (cost g 4))) (Nat.land (ge g.n (v21 g) (cost g 4)) (ge g.n (v22 g) (cost g 4)))))
def ok5 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v10 g) (cost g 5)) (ge g.n (v11 g) (cost g 5))) (Nat.land (ge g.n (v13 g) (cost g 5)) (ge g.n (v14 g) (cost g 5)))) (Nat.land (Nat.land (ge g.n (v19 g) (cost g 5)) (ge g.n (v20 g) (cost g 5))) (Nat.land (ge g.n (v22 g) (cost g 5)) (ge g.n (v23 g) (cost g 5)))))
def ok6 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v12 g) (cost g 6)) (ge g.n (v13 g) (cost g 6))) (Nat.land (ge g.n (v15 g) (cost g 6)) (ge g.n (v16 g) (cost g 6)))) (Nat.land (Nat.land (ge g.n (v21 g) (cost g 6)) (ge g.n (v22 g) (cost g 6))) (Nat.land (ge g.n (v24 g) (cost g 6)) (ge g.n (v25 g) (cost g 6)))))
def ok7 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v13 g) (cost g 7)) (ge g.n (v14 g) (cost g 7))) (Nat.land (ge g.n (v16 g) (cost g 7)) (ge g.n (v17 g) (cost g 7)))) (Nat.land (Nat.land (ge g.n (v22 g) (cost g 7)) (ge g.n (v23 g) (cost g 7))) (Nat.land (ge g.n (v25 g) (cost g 7)) (ge g.n (v26 g) (cost g 7)))))
def ok8 (g : Shared) := (Nat.land (Nat.land (Nat.land (ge g.n (v0 g) (cost g 8)) (ge g.n (v2 g) (cost g 8))) (Nat.land (ge g.n (v6 g) (cost g 8)) (ge g.n (v8 g) (cost g 8)))) (Nat.land (Nat.land (ge g.n (v18 g) (cost g 8)) (ge g.n (v20 g) (cost g 8))) (Nat.land (ge g.n (v24 g) (cost g 8)) (ge g.n (v26 g) (cost g 8)))))
def sparsePass (g : Shared) := Nat.beq (high g.n) (Nat.land (Nat.land (Nat.land (ok0 g) (ok1 g)) (Nat.land (ok2 g) (ok3 g))) (Nat.land (Nat.land (ok4 g) (ok5 g)) (Nat.land (ok6 g) (ok7 g))))
end Speed.F
