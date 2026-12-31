module
public import T31.CAP.Core.Packed

/-! Midpoint bisection of tensor Bernstein coefficients of bidegree (11,4).
Slot 12*j+i represents 2^e + c[i,j]*2^(e-6) for the corresponding real c.
All slot comparisons and both splits are done in parallel. -/
@[expose] public section
namespace T31.Ball.Bern
open CAP
def w : Nat := 256
def headX : Nat := Nat.mul (mask w) (ones (Nat.mul w 12) 5)
def headY : Nat := mask (Nat.mul w 12)
def degree (x : Bool) : Nat := if x then 11 else 4
def stride (x : Bool) : Nat := if x then 1 else 12
def first (x : Bool) : Nat := if x then headX else headY

def step (s z : Nat) := Nat.add z (Nat.shiftRight z (Nat.mul w s))

def pick (h z y : Nat) :=
  Nat.land (mask (Nat.mul w 60)) (Nat.xor y (Nat.land h (Nat.xor z y)))

def halves (s h : Nat) : Nat → Nat → Nat × Nat
| 0,z => (z,z)
| n+1,z =>
  let t := Nat.mul w s
  let ab := halves s h n (step s z)
  let a := Nat.shiftLeft z (n+1)
  (pick h a (Nat.shiftLeft ab.1 t),
   pick (Nat.shiftLeft h (Nat.mul t (n+1))) a ab.2)

def spread (e : Nat) := Nat.mul (Nat.sub (Nat.shiftLeft 1 w) (Nat.shiftLeft 1 e)) (ones w 60)
def leaf (e z : Nat) := Nat.beq (Nat.land z (spread e)) (Nat.shiftLeft (ones w 60) e)
def safe (e z : Nat) := Nat.beq (Nat.shiftRight z (Nat.mul w 60)) 0 &&
  Nat.beq (Nat.land z (spread (e+1))) 0

def check : Nat → Bool → Nat → Nat → Bool
| 0,_,e,z => Nat.blt e w && leaf e z
| n+1,x,e,z =>
  let a := degree x
  let ab := halves (stride x) (first x) a z
  Nat.blt (Nat.add e a) w && (leaf e z || (safe e z &&
    check n (!x) (Nat.add e a) ab.1 && check n (!x) (Nat.add e a) ab.2))

def root (z : Nat) := check 20 true 70 z
end T31.Ball.Bern
