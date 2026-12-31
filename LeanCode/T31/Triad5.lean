module
public import T31.Pool5
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
namespace Cert.Triad5
open Cert Fast4 Pool5
noncomputable section
structure Arm where
  code : Nat
  ax : Nat
  v : Nat
structure Frame where
  left : Arm
  mid : Arm
  right : Arm
  fee : Nat
  rej : Bool
def arm (x h v i : Nat) : Arm := ⟨atN h 24 i,x,atN v 18752 i⟩
def site (w x y z v : Nat) : Frame :=
  ⟨arm x w v 0,arm y w v 1,arm z w v 2,at56 (Nat.shiftRight w 80) 0,w.testBit 72⟩
def cycle (u : Frame) : Frame := ⟨u.mid,u.right,u.left,u.fee,u.rej⟩
def axRange (k a : Nat) :=
   Nat.blt (atN a 12 0) (atN a 12 1) && Nat.ble (atN a 12 1) (Nat.mul (Nat.sub k 1) 128)
def check (k kn : Nat) (m : Row) (u : Frame) :=
  let a := u.left.code
  let b := u.mid.code
  let c := u.right.code
  let A := cellAt m a
  let B := cellAt m b
  let C := cellAt m c
  let g := gMeet A B C
  let D := fromTab u.left.ax 7
  let gi := inverse g
  let col := fun t => fun j => atN t 64 j
  (short m a && short m b && short m c) ||
  (axRange k c && axRange k b && axRange k a &&
    (bif u.rej then Nat.blt g.h big || Nat.blt (support g.h A B C) big else
     Nat.blt (Nat.add big 100000000) g.l && Nat.ble g.l g.h &&
     Nat.beq u.fee (Nat.add (Nat.add (penalty A B C) (penalty B C A)) (penalty C A B)) &&
     rootOK g D && axisOK A B C D gi u.left.ax && axisOK B C A D gi u.mid.ax && axisOK C A B D gi u.right.ax &&
     Nat.beq (col u.left.v 0) a && Nat.beq (col u.mid.v 0) b && Nat.beq (col u.right.v 0) c &&
     cellValid (bare k kn) A B C D (col u.left.v) (col u.mid.v) (col u.right.v)))
def load (p : Pool) (i : Nat) :=
   site (p.key i) (p.a i) (p.b i) (p.c i) (p.bank i)
def here (k kn : Nat) (m : Row) (p : Pool) (i : Nat) :=
  bindN (p.key i) fun w => bindN (p.bank i) fun v =>
  bindN (p.a i) fun x => bindN (p.b i) fun y => bindN (p.c i) fun z =>
  check k kn m (site w x y z v)
def eqArm (a b : Arm) :=
  Nat.beq a.code b.code && Nat.beq a.ax b.ax && Nat.beq a.v b.v
def eqFrame (a b : Frame) :=
  eqArm a.left b.left && eqArm a.mid b.mid && eqArm a.right b.right &&
   Nat.beq a.fee b.fee && (a.rej == b.rej)
def stride (a b : Frame) :=
  !a.rej && Nat.beq (fromTab a.left.ax 7).l (fromTab b.left.ax 7).l &&
   Nat.beq (fromTab a.left.ax 7).h (fromTab b.left.ax 7).h
def twin (a b : Frame) (r : Nat) :=
  bif Nat.beq r 0 then eqFrame a b else
    stride a b && (bif Nat.beq r 1 then eqFrame (cycle a) b else eqFrame (cycle (cycle a)) b)
def share (p : Pool) (n : Nat) (idx back : Row) (i : Nat) :=
   bindN (back i) fun j => Nat.blt (Nat.shiftRight j 2) n &&
    bindN (idx (Nat.shiftRight j 2)) fun t => twin (load p t) (load p i) (atN j 2 0)
end
end Cert.Triad5
