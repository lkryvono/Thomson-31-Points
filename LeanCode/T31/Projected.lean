module
public import T31.Faster

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Speed.G
open Nat
def mask (n : Nat) := Nat.sub (Nat.shiftLeft 1 n) 1
def ones (n : Nat) := Nat.div (mask (Nat.mul 96 n)) (mask 96)
def high (n : Nat) := Nat.shiftLeft (ones n) 95
def ge (n x y : Nat) := Nat.land (high n) (Nat.sub (Nat.add (high n) x) y)
def allGE (n x y : Nat) := Nat.beq (ge n x y) (high n)
def narrow (n x : Nat) := Nat.beq (Nat.land x (Nat.mul (ones n) (mask 47))) x
def strideOnes (w n : Nat) := Nat.div (mask (Nat.mul w n)) (mask w)
def replicateRows (x w n : Nat) := Nat.mul x (strideOnes (Nat.mul 96 w) n)
def wide6 (A : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => Nat.add (get A k) (Nat.shiftLeft (wide6 A k) 15552)
def line (B i : Nat) := field B 128 i
def slope (B i : Nat) := at64 (line B i) 0
def bias (B i : Nat) := at64 (line B i) 1
def env (angles B target : Nat) : Nat → Bool
 | 0 => true
 | k+1 =>
   let left := Nat.add (Nat.mul (slope B k) angles) (Nat.mul (ones 972) (Nat.mul 10000000 (bias B k)))
   allGE 972 left (Nat.mul 10000000 target) && env angles B target k
def rimOK (g : Geometry) (B L R : Nat) :=
  narrow 972 L && narrow 972 R && env g.y B L 3 && env g.z B R 3
-- For each slope, six candidate lower values, one per unordered radial pair.
-- wide6 reverses the order, so the file stores these six digits reversed.
def proj (g : Geometry) (U rim L R X : Nat) : Nat → Bool
 | 0 => true
 | k+1 =>
   let block := field X 576 k
   let dest := Nat.mul (wide6 block 6) (ones 162)
   let base := Nat.add g.f (Nat.add L R)
   let left := Nat.add (Nat.mul (slope U k) g.x)
     (Nat.mul 10000000 (Nat.add base (Nat.mul (ones 972) (bias U k))))
   let right := Nat.mul 10000000 (Nat.add (Nat.add dest (Nat.mul H2 (ones 972))) (replicateRows rim 162 6))
   narrow 6 block && allGE 972 left right && proj g U rim L R X k
def radial (X sides T : Nat) : Nat → Bool
 | 0 => true
 | k+1 =>
   let block := field X 576 k
   let dest := get T (Nat.add (Nat.mul k 2304) 1764)
   let left := Nat.add block (Nat.mul H2 (ones 6))
   let right := Nat.add sides (Nat.mul dest (ones 6))
   allGE 6 left right && radial X sides T k
-- W,z contain signed integer knots offset by 100 and 10^8 respectively.
-- T and M have bias H = 2^46. Verify the unclipped interpolation lower
-- bound, then each spoke adjustment. Right shifts of the last matrix are
-- only used to take one full slope at a time.
def mat (A k : Nat) := field A 221184 k
def share (T M W Z a L Sp : Nat) : Nat → Bool
 | 0 => true
 | k+1 =>
   let j := field L 8 k
   let x := Nat.mul a (at64 W j)
   let u := Nat.mul a (at64 W (Nat.add j 1))
   let y0 := Nat.add (Nat.mul a 100) (at64 Z k)
   let x0 := Nat.add 100000000 x
   let u0 := Nat.add 100000000 u
   let y := mx (Nat.add 100000000 (Nat.mul a (at64 W 0)))
     (mn y0 (Nat.add 100000000 (Nat.mul a (at64 W 16))))
   let cost := above (Nat.mul 21 (Nat.sub (mx y0 y) (mn y0 y))) 2
   let den := Nat.mul 3000000 (Nat.sub (at64 W (Nat.add j 1)) (at64 W j))
   let J := mat T j
   let K := mat T (Nat.add j 1)
   let U := mat M k
   let w := Nat.add (Nat.mul (Nat.sub u0 y) J) (Nat.mul (Nat.sub y x0) K)
   let left := Nat.add w (Nat.mul den Sp)
   let right := Nat.add (Nat.mul den U) (Nat.mul (ones 2304) (Nat.add (Nat.mul (Nat.sub u x) H) (Nat.mul den cost)))
   Nat.blt j 16 && Nat.blt x u && Nat.ble x0 y && Nat.ble y u0 && narrow 2304 U &&
    narrow 2304 J && narrow 2304 K && allGE 2304 left right && share T M W Z a L Sp k
-- Sp is 48 copies of each radial fee expanded to a full matrix by row.
-- The input credit was rounded at 24 bins and duplicated at 48.
def spread (x : Nat) :=
  let u := Nat.land x (mask 4512)
  let v := Nat.mul u (strideOnes 4512 47)
  let d := Nat.land v (Nat.mul (strideOnes 4608 47) (mask 96))
  Nat.lor d (Nat.shiftLeft (get x 47) 216576)
def byRow (x : Nat) := Nat.mul (spread x) (ones 48)
def byCol (x : Nat) := replicateRows x 48 48
-- An active slope supplies two successive lower potentials.
def step (x A y : Nat) :=
  narrow 48 y && allGE 2304 (Nat.add (byRow x) A) (Nat.add (byCol y) (Nat.mul H (ones 2304)))
def column (A b : Nat) :=
  Nat.land (Nat.shiftRight A (Nat.mul b 96)) (Nat.mul (strideOnes 4608 48) (mask 96))
def route (M P b k : Nat) :=
  let A := mat M k
  let x := field A 4608 b
  let y := field P 4608 0
  let z := field P 4608 1
  if step x A y && step y A z then Nat.add (spread z) (column A b) else 0
def marks := Nat.shiftLeft (strideOnes 4608 48) 95
def finish (V x : Nat) :=
  Nat.land marks (Nat.sub (Nat.add marks x) (Nat.mul (strideOnes 4608 48) (Nat.add H V)))
-- First pass handles one witness per row. Three exceptional rows use
-- a second slope. Each witness occupies exactly two K-vectors.
def live (M slots tape V b i : Nat) :=
  let k := field slots 8 i
  if Nat.blt k 17 then finish V (route M (field tape 9216 i) b k) else 0
def cyclic (M slots tape V : Nat) : Nat → Bool
 | 0 => true
 | b+1 =>
   let first := live M slots tape V b b
   let good := if Nat.ble 11 b && Nat.blt b 14 then Nat.lor first (live M slots tape V b (Nat.add 37 b)) else first
   Nat.beq good marks && cyclic M slots tape V b
end Speed.G
