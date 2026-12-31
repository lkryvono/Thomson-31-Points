module
public import T31.ReachGate
public import T31.Charges13
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane Toll G16.Speed
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
structure Till where
  K : Nat
  c : Nat
  count : Nat
  n : Nat
  offsets : Nat
  left : Nat → Nat → Nat
  right : Nat → Nat → Nat

def Till.lo (t : Till) (i : Nat) := field t.offsets 16 (Nat.mul 2 i)
def Till.span (t : Till) (i : Nat) := field t.offsets 16 (Nat.add (Nat.mul 2 i) 1)
def Till.Contains (t : Till) (i j : Nat) := ∃ x, x<t.span i ∧ j=t.lo i+x

def hot (r : Roll) (k : Nat) :=
  Nat.beq (Nat.add (r.b (r.a (Nat.div k 6))).base (Nat.mod k 6)) k
def markedPages (r : Roll) (p : Nat) :=
  let v := (r.b p).base
  Nat.beq (Nat.mod v 6) 0 && Nat.beq (r.b (r.a (Nat.div v 6))).base v

def pay (t : Till) (r : Roll) (a : Account) (z y i : Nat) :=
  let k := Nat.add (Nat.mul z t.n) y
  let d := a.debit i
  bif hot r k then
    Nat.blt i a.size &&
    Nat.beq d.X (Nat.shiftRight (r.bill k) (Nat.mul 96 (Nat.sub 5 (Nat.mod k 6)))) &&
    Lanes.every (fun p => Nat.beq (d.P p) (t.left z p) && Nat.beq (d.Q p) (t.right y p)) t.c
  else true
def billTest (t : Till) (r : Roll) (a : Ledger) (i : Nat) :=
  let b := a i
  let x := Nat.div i t.K
  let y := Nat.mod i t.K
  Nat.beq b.rate.d t.c && Nat.beq b.rate.length t.count &&
  Lanes.every (fun j => Lanes.every (fun k =>
    pay t r b (Nat.add (t.lo x) j) (Nat.add (t.lo y) k)
      (Nat.add (Nat.mul j (t.span y)) k)) (t.span y)) (t.span x)

def Scope (f : Nat → Bool) (l u : Nat) := ∀ j, l≤j → j<u → f j=true
def smallBatch (f : Nat → Bool) (l n : Nat) :=
  Lanes.every (fun j => f (Nat.add l j)) n
theorem tested {f : Nat → Bool} {l n : Nat} (u : Nat) (e : l+n=u)
    (h : smallBatch f l n=true) : Scope f l u := by
  intro j x y
  subst u
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [smallBatch,Lanes.every,Bool.and_eq_true] at h
    by_cases b : j < l+n
    · exact ih h.1 b
    · rw [show j=l+n by omega];exact h.2
theorem combine {f : Nat → Bool} {l u : Nat} (m : Nat) (x : Scope f l m)
    (y : Scope f m u) : Scope f l u :=
  fun k a b => if h : k<m then x k a h else y k (by omega) b
end G16.Zone
end
