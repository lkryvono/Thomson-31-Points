module
public import T31.Naturals
public import T31.Dmix

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Z
open Zonal Cert.Z
noncomputable section

theorem mu_real {n k : ℕ} (a : k ≤ n) : (mu n k:ℝ) = μ n k := by
  change (((n-k)*(n+k+1) : ℕ) : ℝ) = _
  rw [Nat.cast_mul,Nat.cast_sub a,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  rfl

theorem den_pos (k : ℕ) : 0 < (topD k:ℝ) := by
  induction k with
  | zero => norm_num [topD]
  | succ k ih =>
    change 0 < ((topD k * (2*(k+1)):ℕ):ℝ)
    rw [Nat.cast_mul]
    exact mul_pos ih (by positivity)

theorem top_real (n k : ℕ) : (topN n k:ℝ) = topD k * D n k 1 := by
  induction k with
  | zero =>
    rw [D_one (Nat.zero_le _)]
    simp [top,topN,topD]
  | succ k ih =>
    change ((topN n k * mu n k : ℕ) : ℝ) = ((topD k * (2*(k+1)):ℕ):ℝ)*_
    rw [Nat.cast_mul,ih,Nat.cast_mul]
    by_cases h : k < n
    · rw [mu_real h.le,D_one h.le,D_one h,top,top,Finset.prod_range_succ]
      push_cast
      field_simp
    rw [D_hi (show n < k+1 by omega)]
    have u : mu n k = 0 := by
      change (n-k)*(n+k+1) = 0
      rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
    rw [u,Nat.cast_zero,mul_zero,mul_zero]

theorem cap_real (n : ℕ) : (Cert.Z.cap n:ℝ) = 384 * bound n := by
  change ((16 * topN n 4 + 192 * topN n 3 + 144 * topN n 2 : ℕ):ℝ) = _
  push_cast
  rw [top_real,top_real,top_real,show topD 4 = 384 by rfl,show topD 3 = 48 by rfl,show topD 2 = 8 by rfl]
  unfold bound
  push_cast
  ring
end
end T31.One.Z
