module
public import T31.Root4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
noncomputable section

theorem floor_div (n : ℕ) {d : ℕ} (p : 0 < d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
  apply (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr
  exact_mod_cast Nat.div_mul_le_self n d

theorem ceil_div (n : ℕ) {d : ℕ} (p : 0 < d) :
    (n:ℝ)/d ≤ (((n+(d-1))/d:ℕ):ℝ) := by
  have t := Nat.mod_add_div (n+(d-1)) d
  have u := Nat.mod_lt (n+(d-1)) p
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
  rw [mul_comm]
  exact_mod_cast (show n ≤ d*((n+(d-1))/d) by omega)

theorem sub_up (m n : ℕ) : (m:ℝ)-n ≤ ((m-n:ℕ):ℝ) := by
  rcases le_total m n with l|l
  · rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero]; exact sub_nonpos.mpr (by exact_mod_cast l)
  exact (Nat.cast_sub l).symm.le

theorem sub_down {m n : ℕ} {a : ℝ} (pos : 0 ≤ a) (l : (m:ℝ)-n ≤ a) :
    ((m-n:ℕ):ℝ) ≤ a := by
  rcases le_total m n with h|h
  · rwa [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  rwa [Nat.cast_sub h]

end
end T31.One
