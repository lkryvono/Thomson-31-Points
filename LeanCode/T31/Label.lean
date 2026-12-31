module
public import T31.X2Fold

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Pilot.F
open Nat
def mask (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def ones (n : Nat) := Nat.div (mask (Nat.mul 96 n)) (mask 96)
def high (n : Nat) := Nat.shiftLeft (ones n) 95
def col (n x b w : Nat) := Nat.land (Nat.shiftRight x b) (Nat.mul (ones n) (mask w))
def ge (n x y : Nat) := Nat.land (high n) (Nat.sub (Nat.add (high n) x) y)
def label (n T b : Nat) :=
  Nat.add (Nat.mul 6 (col n T (Nat.add b 4) 4)) (col n T b 4)
def keys (n T : Nat) :=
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
 | k+1 => Nat.add (gains n d X k) (Nat.mul (eqMask n X k) (transfer d k))
def part (N W n T j i alpha : Nat) :=
  let b := Nat.add 48 (Nat.mul j 8)
  let u := col n T (Nat.add b 4) 4
  let o := col n T b 4
  let t := Nat.sub (Nat.add o (Nat.mul 5 (ones n))) u
  let x := gains n (node N (Nat.add i (Nat.mul 3 j))) t 11
  Nat.add (Nat.mul S x) (Nat.mul alpha (weigh n W u 6))
def price (N W V n T v : Nat) :=
  let p := field V 384 v
  let x := part N W n T 0 (Nat.mod v 3) (at64 p 3)
  let y := part N W n T 1 (Nat.mod (Nat.div v 3) 3) (at64 p 4)
  let z := part N W n T 2 (Nat.div v 9) (at64 p 5)
  Nat.add (Nat.mul (ones n) (Nat.mul (at64 p 2) S)) (Nat.add x (Nat.add y z))
def route (b k j : Nat) :=
  let base := Nat.land 1 (Nat.shiftRight b j)
  let top := Nat.land 1 (Nat.shiftRight k j)
  Nat.add base (if Nat.beq b 8 then Nat.add top top else top)
def corner (b k : Nat) :=
  Nat.add (route b k 0) (Nat.add (Nat.mul 3 (route b k 1)) (Nat.mul 9 (route b k 2)))
def all8 (N W V n T cost b : Nat) : Nat → Nat
 | 0 => high n
 | k+1 => Nat.land (ge n (price N W V n T (corner b k)) cost) (all8 N W V n T cost b k)
def paid (N W V B n T b : Nat) :=
  let loss := at64 B (Nat.add 2 (Nat.mul 3 b))
  let cost := Nat.mul S (Nat.add (col n T 0 48) (Nat.mul (ones n) (Nat.add (Nat.mul 4 C) loss)))
  all8 N W V n T cost b 8
def root (N W V B T : Nat) :=
  Nat.xor (high 8436) (paid N W V B 8436 T 8)
def children (N W V B n T active : Nat) : Nat → Bool
 | 0 => true
 | k+1 => Nat.beq (Nat.land active (paid N W V B n T k)) active && children N W V B n T active k
-- Sparse gather. Every set bit in the root residue must occur, and every
-- gathered record is compared with all 96 bits of its actual source.
def gather (T I R : Nat) : Nat → Nat
 | 0 => 0
 | k+1 =>
   let i := field I 16 k
   let bit := if Nat.blt i 8436 && Nat.beq (field T 96 i) (field R 96 k)
     then Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 i)) else 1
   Nat.lor bit (gather T I R k)
def sparse (T M I R : Nat) := Nat.beq (gather T I R 37) M
end Pilot.F
