module
public import T31.BankFast
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert.Pool5
open Cert Fast4
noncomputable section
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
def bare (k kn : Nat) : Data := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,k,kn,0,0,0,0,0⟩
def short (m : Row) (w : Nat) :=
  Nat.blt 85200000000 (at40 (m (atN w 12 0)) 0)
def gridOK (k : Nat) (m : Row) (w x y z : Nat) :=
  every (fun i => bindN (atN w 24 i) fun p =>
    Nat.blt (atN p 12 0) (atN p 12 1) && (atN p 12 1 ≤! (k -! 1) *! 128)) 3 &&
  let a := cellAt m (atN w 24 0)
  let b := cellAt m (atN w 24 1)
  let c := cellAt m (atN w 24 2)
  let g := gMeet a b c
  bif Nat.testBit w 72 then Nat.blt g.h big || Nat.blt (support g.h a b c) big else
  Nat.blt (big +! 100000000) g.l && g.l ≤! g.h &&
  (at56 (Nat.shiftRight w 80) 0 =! penalty a b c +! penalty b c a +! penalty c a b) &&
  let D := fromTab x 7
  let gi := inverse g
  rootOK g D && axisOK a b c D gi x && axisOK b c a D gi y && axisOK c a b D gi z
def line (k kn : Nat) (m : Row) (w x y z v : Nat) :=
  let a := atN w 24 0
  let b := atN w 24 1
  let c := atN w 24 2
  (short m a && short m b && short m c) ||
   (gridOK k m w x y z && (w.testBit 72 ||
    (Nat.beq (column v 0 0) a && Nat.beq (column v 1 0) b && Nat.beq (column v 2 0) c &&
     cellValid (bare k kn) (cellAt m a) (cellAt m b) (cellAt m c)
       (fromTab x 7) (column v 0) (column v 1) (column v 2))))
def axis (q : B4.Pack) (w i : Nat) := q.r.t.axes (atN (Nat.shiftRight w 136) 16 i)
structure Pool where
  n : Nat
  key : Row
  a : Row
  b : Row
  c : Row
  bank : Row
def paying (k kn : Nat) (m : Row) (p : Pool) (i : Nat) :=
  bindN (p.key i) fun w => bindN (p.bank i) fun v =>
  bindN (p.a i) fun x => bindN (p.b i) fun y => bindN (p.c i) fun z =>
  line k kn m w x y z v
def link (q : B4.Pack) (g : Row) (p : Pool) (which : Row) (i : Nat) :=
  bindN (which i) fun j => Nat.blt j p.n &&
  bindN (q.r.t.box i) fun w =>
   (atN w 136 0 =! atN (p.key j) 136 0) &&
   (axis q w 0 =! p.a j) && (axis q w 1 =! p.b j) &&
   (axis q w 2 =! p.c j) && (g i =! p.bank j)
end
end Cert.Pool5
