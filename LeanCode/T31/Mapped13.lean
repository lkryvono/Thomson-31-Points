module
public import T31.Charges13
@[expose] public section
noncomputable section
namespace G16.Toll
open Speed
/-- Matrix J occurs with both orientations, with the two flank colours
interchanged as well as the two spatial axes on reversal. -/
structure Target where
  J : Nat
  u : Nat
  p : Nat
  q : Nat
  rev : Bool
namespace Target
variable (t : Target) (a : Ledger) (K : Nat)
def pair (i j : Nat) := bif t.rev then j*K+i else i*K+j
def test (i j : Nat) :=
  Nat.beq (G.get t.J (48*i+j)) (G.get ((a (t.pair K i j)).rate.T t.p t.q) (6*t.u))
def scan := Lanes.every (fun i => Lanes.every (t.test a K i) K) K
def Same := ∀ i j, i<K → j<K →
  G.get t.J (48*i+j) = G.get ((a (t.pair K i j)).rate.T t.p t.q) (6*t.u)
theorem all {f : Nat → Bool} {n i : Nat} (h : Lanes.every f n = true) (b : i<n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Lanes.every,Bool.and_eq_true] at h
    by_cases q : i<n
    · exact ih h.1 q
    · rw [show i=n by omega];exact h.2
theorem ok {t : Target} {a : Ledger} {K : Nat} (h : t.scan a K = true) : t.Same a K :=
  by
    intro i j hi hj
    unfold scan at h
    have e := all h hi
    have a := all e hj
    exact Nat.beq_eq.mp a
end Target
end G16.Toll
end
