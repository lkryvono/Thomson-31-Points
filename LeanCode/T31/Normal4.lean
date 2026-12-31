module
public import T31.Levels4
public import T31.PadCell4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def rect (a b c : ℕ) := a+16777216*b+281474976710656*c
def keyed (p : TP) (j h : ℕ) := get 72 (costW p j) 0 = h
def skip (p : TP) (j : ℕ) := (costW p j).testBit 72
def allow (p : TP) (j : ℕ) := raw4 (costW p j) 4
def curveFee (p : TP) (j k : ℕ) := (charged p j k:ℝ)
def Plain (p : TP) (j h : ℕ) :=
  ∃ X Y : ℕ → ℝ, (∀ k, k<8 → Valued p h k (X k)) ∧
    Oct (curveFee p j 0) (curveFee p j 1) (curveFee p j 2) X Y ∧ Y 6 + curveFee p j 3 ≤ (p.goal:ℝ)

theorem low73 (x : ℕ) : atN (atN x 73 0) 72 0 = atN x 72 0 := by
  simp only [fetch,pow_zero,Nat.div_one,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (show 72≤73 by decide))]

theorem test73 (x : ℕ) : (atN x 73 0).testBit 72 = x.testBit 72 := by
  change (get 73 x 0).testBit 72 = _
  rw [get_bit];simp

theorem clear73 {x : ℕ} (a : x<2^73) (b : x.testBit 72 = false) : atN x 72 0 = x := by
  have t : x < 2^72 := lt_of_not_ge (fun h => by
    have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h a
    rw [b] at this;contradiction)
  rw [fetch,pow_zero,Nat.div_one,Nat.mod_eq_of_lt t]

theorem normal {p : TP} {w : Wire} {a b c j : ℕ} (walk : walk4 p w = true)
    (hj : j<w.n) (ne : w.exc.testBit (168*j) = false)
    (k : atN (get 168 w.t j) 72 0 = rect a b c) :
    keyed p j (rect a b c) ∧ (skip p j = true ∨ Plain p j (rect a b c)) := by
  have u := fees_at walk hj
  rw [← u.key,low73] at k
  refine ⟨k,?_⟩
  cases h : (costW p j).testBit 72 with
  | true => exact Or.inl h
  | false =>
    have key : get 168 w.t j = rect a b c := by
      rw [← u.key,← clear73 (fetch_lt ..) (by rw [test73,h]),low73,k]
    have av : live w j = true := by rw [live,← u.key,test73,ne,h];rfl
    obtain ⟨X,Y,x,o,l⟩ := (levels_sound (Bool.and_eq_true_iff.mp walk).1 hj av).claim
    rw [key] at x
    right
    refine ⟨X,Y,x,?_,?_⟩
    · unfold curveFee
      rw [u.a,u.b,u.c];exact o
    unfold curveFee
    rw [u.j];exact l
end
end T31.One.Lane
