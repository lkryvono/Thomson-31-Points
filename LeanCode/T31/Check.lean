module
meta import T31Reader

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
loadShared "Check.bin"
noncomputable section
namespace Cert
structure Data where
  (M tail W C mu T G roles adj E box h F m A k kn B w sb free debt : Nat)
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
noncomputable def unit : Nat := 100000000000
noncomputable def bindN (e : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun n _ => k n) (e +! 1)
noncomputable def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n
noncomputable def sigma (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n +! sigma f n
noncomputable def atN (v w i : Nat) := Nat.land (Nat.shiftRight v (w *! i)) (Nat.pred (Nat.shiftLeft 1 w))
noncomputable def at40 (v i : Nat) := atN v 40 i
noncomputable def pid (i j : Nat) := bif Nat.ble i j then (j *! (j +! 1)) /! 2 +! i else (i *! (i +! 1)) /! 2 +! j
noncomputable def em (d : Data) (q l : Nat) := at40 d.M (q *! 7 +! l)
noncomputable def field (d : Data) (e i : Nat) := atN d.E 5 (4 *! e +! i)
noncomputable def opp (d : Data) (e : Nat) := pid (field d e 2) (field d e 3)
noncomputable def role (d : Data) (q : Nat) := atN d.roles 8 q
noncomputable def lo (d : Data) (e : Nat) := at40 d.box (2 *! e)
noncomputable def hi (d : Data) (e : Nat) := at40 d.box (2 *! e +! 1)
noncomputable def isEdge (r : Nat) := 2 ≤! r && r ≤! 88
noncomputable def mask (d : Data) (i : Nat) := atN d.adj 32 i
noncomputable def guard (d : Data) (q r : Nat) :=
  (at40 d.W (2 *! q) ≤! (bif isEdge r then lo d (r -! 2) else 85300000000)) &&
  ((bif isEdge r then hi d (r -! 2) else 200000000000) ≤! at40 d.W (2 *! q +! 1))
noncomputable def orient (d : Data) (x i : Nat) := field d (x /! 2) (Nat.xor i (Nat.mod x 2))
noncomputable def cyclic (d : Data) (x y : Nat) :=
  x ≤! 173 && (orient d x 1 =! orient d y 0) && (orient d x 2 =! orient d y 1)
noncomputable def topology (d : Data) :=
  every (fun e => bindN (field d e 0) fun i => bindN (field d e 1) fun j =>
    Nat.blt i j && j ≤! 30 && (role d (pid i j) =! e +! 2) &&
    (51900000000 ≤! lo d e && Nat.blt (lo d e) (hi d e) && hi d e ≤! 106230000000)) 87 &&
  every (fun j => every (fun i => bindN (pid i j) fun q => bindN (role d q) fun r =>
    guard d q r && BEq.beq (Nat.testBit (mask d i) j) (isEdge r) &&
    BEq.beq (Nat.testBit (mask d j) i) (isEdge r) &&
    (bif isEdge r then pid (field d (r -! 2) 0) (field d (r -! 2) 1) =! q
     else (r =! 0) || (r =! 1 && (Nat.land (mask d i) (mask d j) =! 0)) ||
        (128 ≤! r && r ≤! 214 && (opp d (r -! 128) =! q)))) j) 31 &&
  every (fun f => bindN (atN d.F 24 f) fun u => bindN (atN u 8 0) fun a =>
    bindN (atN u 8 1) fun b => bindN (atN u 8 2) fun c =>
    cyclic d a b && cyclic d b c && cyclic d c a) 58 &&
  (sigma (fun x => Nat.shiftLeft 1 (8 *! atN d.F 8 x)) 174 =!
    (Nat.pred (Nat.pow 256 174)) /! 255)
noncomputable def pad : Nat := 4503599627370496
noncomputable def fac : Nat := 1125899906842624
noncomputable def unitV : Nat := Nat.pred (Nat.pow 2 (128 *! 31)) /! Nat.pred (Nat.pow 2 128)
noncomputable def revG (a : Nat) (flip : Bool) :=
  sigma (fun i => Nat.shiftLeft (atN a 56 i) (128 *! (bif flip then 30 -! i else i))) 31
noncomputable def dotG (a b : Nat) := atN (a *! b) 128 30
noncomputable def sqmatrix (d : Data) (l : Nat) :=
  bindN (Nat.shiftRight d.G (l *! 53816)) fun g =>
  every (fun j => bindN (revG (atN g 1736 j) true) fun b =>
    every (fun i => bindN (revG (atN g 1736 i) false) fun a =>
      bindN (pid i j) fun q =>
      bindN (bif Nat.beq i j then 0 else d.mu) fun u =>
      bindN (bif Nat.beq l 0 then u else bif Nat.beq l 1 then (u +! 1) /! 3 else 0) fun neg =>
      bindN (bif Nat.beq l 0 then (u *! at40 d.C q +! 50000000000) /! unit else 0) fun pos =>
      bindN (dotG a b +! 31 *! pad *! pad +! fac *! neg) fun lhs =>
      bindN (pad *! (dotG a unitV +! dotG unitV b) +! fac *! (em d q l +! pos)) fun rhs =>
        (31 *! (lhs -! rhs +! (rhs -! lhs)) ≤! fac)) (j +! 1)) 31
noncomputable def diag (d : Data) :=
  sigma (fun j => sigma (fun l => em d (pid j j) l) 7) 31 +! 31 *! sigma (fun l => at40 d.tail l) 17
noncomputable def total (d : Data) :=
  bindN (sigma (fun i => at40 d.h i) 31) fun h =>
  bindN (sigma (fun j => sigma (fun i => bindSquare (at40 d.C (pid i j))) j) 31) fun c =>
  bindN (sigma (fun j => sigma (fun i => (fun q => bif (role d q ≤! 1) then at40 d.A (q *! d.k) else 0) (pid i j)) j) 31) fun free =>
  free =! d.free && d.mu ≤! unit && d.T ≤! 155 *! unit &&
  (diag d +! 217 +! 1860 +! 38553083806400 +! (h *! 628318530718 +! (unit -! 1)) /! unit +!
    (d.mu *! (c +! (155 *! unit -! d.T) *! unit) +! (unit *! unit -! 1)) /! (unit *! unit)
    ≤! free +! d.debt)
where
  bindSquare (y : Nat) := (y -! unit +! (unit -! y)) *! (y -! unit +! (unit -! y))
noncomputable def ones : Nat := (Nat.pred (Nat.pow 2 (96 *! 1149))) /! Nat.pred (Nat.pow 2 96)
noncomputable def tails (d : Data) : Nat :=
  unit *! Radq24 +! Radq7 *! at40 d.tail 0 +! Radq8 *! at40 d.tail 1 +! Radq9 *! at40 d.tail 2 +! Radq10 *! at40 d.tail 3 +! Radq11 *! at40 d.tail 4 +! Radq12 *! at40 d.tail 5 +! Radq13 *! at40 d.tail 6 +! Radq14 *! at40 d.tail 7 +! Radq15 *! at40 d.tail 8 +! Radq16 *! at40 d.tail 9 +! Radq17 *! at40 d.tail 10 +! Radq18 *! at40 d.tail 11 +! Radq19 *! at40 d.tail 12 +! Radq20 *! at40 d.tail 13 +! Radq21 *! at40 d.tail 14 +! Radq22 *! at40 d.tail 15 +! Radq23 *! at40 d.tail 16
noncomputable def row (u v : Nat) : Nat :=
  v +! Radq0 *! at40 u 0 +! Radq1 *! at40 u 1 +! Radq2 *! at40 u 2 +! Radq3 *! at40 u 3 +! Radq4 *! at40 u 4 +! Radq5 *! at40 u 5 +! Radq6 *! at40 u 6
noncomputable def norm (d : Data) := sigma (fun i => at40 d.tail i) 17
noncomputable def valid (o top p len : Nat) :=
  Nat.beq (Nat.land top ((p +! top) -! len *! o)) top
noncomputable def outer (d : Data) :=
  bindN ones fun o => bindN (Nat.shiftLeft o 95) fun top =>
  bindN (tails d) fun tl => bindN (norm d) fun norm0 =>
  every (fun j => every (fun i => bindN (pid i j) fun q => bindN (role d q) fun r =>
    bif isEdge r then true else
    bindN (Nat.shiftRight d.M (q *! 280)) fun u =>
    bindN (4 *! unit *! (norm0 +! sigma (at40 u) 7)) fun amt =>
    bindN (row u tl) fun p =>
    bif r ≤! 1 then valid o top (p +! (bif r =! 1 then Nat.mod (Nat.shiftLeft o 92) (Nat.shiftLeft 1 (96 *! 197)) else 0))
        (amt +! at40 d.A (q *! d.k) *! unit)
    else every (fun k => valid o top (p +! Radq25 *! at40 d.m ((r -! 128) *! d.k +! k))
          (amt +! at40 d.A (q *! d.k +! k) *! unit)) d.k) j) 31
noncomputable def common (d : Data) := (d.k ≤! 64 && 2 ≤! d.k) && topology d && total d && every (sqmatrix d) 7 && outer d
end Cert
