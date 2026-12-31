module
public import T31.PaneLink
public import T31.Deny13
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane Deny G16.Speed
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000

/-- t contains squared knots including a second copy of the last one.
The only raw input used to prove an absence is this table. -/
structure Rail where
  n : Nat
  short : Nat
  t : Nat
def Rail.h (g : Rail) (i : Nat) := field g.t 80 i
def Rail.square (g : Rail) (i : Nat) : Band :=
  ⟨g.h i,g.h (Nat.sub i 1),g.h (Nat.add i 1)⟩
def Rail.gap (g : Rail) (l u k : Nat) : Band :=
  ⟨g.h k,g.h (Nat.sub l 1),g.h u⟩
def Rail.high (g : Rail) (y z : Nat) :=
  bif Nat.blt y g.short || Nat.blt z g.short then g.n else g.short

/-- a chooses the first active page at each block of six consecutive
ordered pairs. The two pages must agree on their invoice. -/
structure Roll where
  b : Book
  frames : Nat
  a : Nat → Nat
def Roll.bill (r : Roll) (k : Nat) := (r.b (r.a (Nat.div k 6))).bill

def marks (n : Nat) : Nat :=
  Nat.mul (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 n)) 1) 4294967295) 2147483648
def marker := (List.range 163).all fun n =>
  (List.range n).all fun j => (marks n).testBit (32*j+31)
theorem marker_ok : marker = true := by decide +kernel

/-- The top bit in each packed reference is zero on this live interval. -/
def live (r : Roll) (k l u p : Nat) :=
  let f := r.b p
  let v := Nat.add (Nat.mul 162 (Nat.mod k 6)) (Nat.sub l f.shift)
  Nat.blt p r.frames && Nat.beq (Nat.add f.base (Nat.mod k 6)) k &&
  Nat.ble f.shift l && Nat.ble u (Nat.add f.shift 162) &&
  Nat.beq f.bill (r.bill k) &&
  Nat.beq (Nat.land (Nat.shiftRight f.refs (Nat.mul 32 v)) (marks (Nat.sub u l))) 0

def check (g : Rail) (r : Roll) (y z : Nat) : Nat → Nat → Nat → Bool
  | 0,l,_ => Nat.beq l (g.high y z)
  | n+1,l,T =>
    let u := Nat.land T 511
    let a := Nat.land (Nat.shiftRight T 10) 65535
    Nat.blt l u &&
      (bif T.testBit 9 then live r (Nat.add (Nat.mul z g.n) y) l u a
       else Deny.test (g.square y) (g.square z) (g.gap l u a)) &&
      check g r y z n u (Nat.shiftRight T 26)
def batch (g : Rail) (r : Roll) (k n T : Nat) :=
  Lanes.every (fun i =>
    let v := field T 448 i
    let a := Nat.add k i
    check g r (Nat.mod a g.n) (Nat.div a g.n) (Nat.land v 31) 0 (Nat.shiftRight v 5)) n
def Covered (g : Rail) (r : Roll) (l u : Nat) :=
  ∀ k, l ≤ k → k < u → ∃ n T, check g r (k%g.n) (k/g.n) n 0 T = true
theorem part {g : Rail} {r : Roll} {l n T : Nat} (u : Nat) (e : l+n=u)
    (h : batch g r l n T = true) : Covered g r l u := by
  intro k a b
  have v (j : Nat) (q : j<n) :
      let x := field T 448 j
      check g r ((l+j)%g.n) ((l+j)/g.n) (Nat.land x 31) 0 (Nat.shiftRight x 5) = true := by
    clear e a b
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [batch,Lanes.every,Bool.and_eq_true] at h
      by_cases m : j<n
      · exact ih h.1 m
      · rw [show j=n by omega];exact h.2
  have t := v (k-l) (by omega)
  rw [Nat.add_sub_of_le a] at t
  exact ⟨_,_,t⟩
theorem join {g : Rail} {r : Roll} {l u : Nat} (m : Nat)
    (x : Covered g r l m) (y : Covered g r m u) : Covered g r l u :=
  fun k a b => if h : k<m then x k a h else y k (by omega) b
end G16.Zone
end
