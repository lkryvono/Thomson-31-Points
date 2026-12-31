module
public import T31.Gate4

@[expose] public section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

/-- Separate into a digit at position 23, a low remainder with free top bit,
    and an irrelevant multiple of radix to the power 24. -/
def Parts (x m : ℕ) :=
  m < 2^103 ∧ ∃ a b, a < 2^2391 ∧ x = a + 2^2392*m + 2^2496*b

theorem separate {ι : Type} [Fintype ι] (f p : ι → ℕ) (s : ∑ i, f i < 2^103) :
    Parts (∑ i, (2^104)^(p i) * f i) (∑ i, if p i = 23 then f i else 0) := by
  let lo := fun i => if p i < 23 then (2^104)^(p i) * f i else 0
  let hi := fun i => if 23 < p i then (2^104)^(p i-24) * f i else 0
  refine ⟨lt_of_le_of_lt (sum_le_sum fun i _ => ?_) s,∑ i, lo i,∑ i, hi i,?_,?_⟩
  · split <;> simp
  · calc
      _ ≤ (2^104)^22 * ∑ i, f i := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        unfold lo
        split
        · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
        simp
      _ < (2^104)^22 * 2^103 := Nat.mul_lt_mul_of_pos_left s (by positivity)
      _ = 2^2391 := by decide +kernel
  · rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (p i) 23 with h|h|h
    · simp [lo,hi,h,h.ne,not_lt.mpr h.le]
    · simp [lo,hi,h,show (2^104)^23 = (2^2392:ℕ) by decide]
    simp only [lo,hi,h,if_true,if_neg h.ne',if_neg (not_lt.mpr h.le),zero_add,mul_zero]
    conv_lhs => rw [show p i = 24+(p i-24) from by omega,pow_add]
    rw [mul_assoc,show (2^104)^24 = (2^2496:ℕ) by decide]

theorem recover_word {x a b m n : ℕ} (u : Parts a m) (v : Parts b n)
    (k : ℕ) (e : x+b = a+2^2496*k) :
    atN (x+2^2391+2^2495) 104 23 + n = 2^103 + m := by
  obtain ⟨pm,r,s,pr,ea⟩ := u
  obtain ⟨pn,t,w,pt,eb⟩ := v
  rw [fetch]
  norm_num
  omega

end
end T31.One.Lane
