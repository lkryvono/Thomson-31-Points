module
public import T31.Projected

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Speed.G
open Nat
-- On this bin all retained indices are first in sorted order. A positive
-- point test dispenses with the mean-value fallback on that lane.
def support (N i : Nat) :=
  let a := point (node N (Nat.mod i 162))
  let b := point (node N (jOf (Nat.div i 162)))
  let c := point (node N (kOf (Nat.div i 162)))
  let p := (a.u.pp b.u).pp c.u
  let A := (gram a b c).xp (pt (Nat.add C 40000000000))
  let g := ((A.a p).xp (pt (Nat.add C 2859750000))).s p
  Nat.ble C g.h
def testSupport (N : Nat) : Nat → Bool
  | 0 => true
  | n+1 => support N n && testSupport N n
def six (v : Nat) :=
  let a := get v 0
  let b := get v 1
  let c := get v 2
  Nat.add (Nat.add c c) (Nat.shiftLeft (Nat.add (Nat.add b c)
    (Nat.shiftLeft (Nat.add (Nat.add b b) (Nat.shiftLeft (Nat.add (Nat.add a c)
    (Nat.shiftLeft (Nat.add (Nat.add a b) (Nat.shiftLeft (Nat.add a a) 96)) 96)) 96)) 96)) 96)
def admissible (N slots M : Nat) :=
  let xs := strideOnes 8 51
  let high := Nat.mul xs 248
  let rec nonneg : Nat → Bool
    | 0 => true
    | n+1 => Nat.ble C (at64 (node N n) 3) && nonneg n
  nonneg 258 && Nat.beq (Nat.land slots high) 0 && Nat.beq (Nat.shiftRight slots 408) 0 &&
    Nat.beq (Nat.shiftRight M 1769472) 0
def bare (c d : Nat) := Nat.sub (Nat.mul 4 (Nat.add c d)) (Nat.mul 7 H)
def shortShare (T M W Z a L Sp : Nat) : Nat → Bool
 | 0 => true
 | k+1 =>
   let j := field L 8 k
   let x := Nat.mul a (at64 W j)
   let u := Nat.mul a (at64 W (Nat.add j 1))
   let y0 := Nat.add (Nat.mul a 100) (at64 Z k)
   let x0 := Nat.add 100000000 x
   let u0 := Nat.add 100000000 u
   let y := mx (Nat.add 100000000 (Nat.mul a (at64 W 0)))
     (mn y0 (Nat.add 100000000 (Nat.mul a (at64 W 6))))
   let cost := above (Nat.mul 21 (Nat.sub (mx y0 y) (mn y0 y))) 2
   let den := Nat.mul 3000000 (Nat.sub (at64 W (Nat.add j 1)) (at64 W j))
   let J := mat T j
   let K := mat T (Nat.add j 1)
   let U := mat M k
   let w := Nat.add (Nat.mul (Nat.sub u0 y) J) (Nat.mul (Nat.sub y x0) K)
   let left := Nat.add w (Nat.mul den Sp)
   let right := Nat.add (Nat.mul den U) (Nat.mul (ones 2304) (Nat.add (Nat.mul (Nat.sub u x) H) (Nat.mul den cost)))
   Nat.blt j 6 && Nat.beq y y0 && Nat.blt x u && Nat.ble x0 y && Nat.ble y u0 && narrow 2304 U &&
    narrow 2304 J && narrow 2304 K && allGE 2304 left right && shortShare T M W Z a L Sp k
end Speed.G
