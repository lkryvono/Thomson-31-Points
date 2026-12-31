module
public import T31.Numbers

@[expose] public section
namespace T31.Fix
open Speed
noncomputable section
variable {a b : ℕ}

theorem w_pos (h : 0 < a) : 0 < w a := div_pos (by exact_mod_cast h) pos
theorem w_mono (h : a ≤ b) : w a ≤ w b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) pos.le

theorem pp_lo (a b : ℕ) : w (a*b/Speed.S) ≤ w a*w b := by
  have t := div_lo (a*b) Speed.S
  rw [castS,Nat.cast_mul] at t
  unfold w
  have := pos
  field_simp
  exact t
theorem pp_hi (a b : ℕ) : w a*w b ≤ w (above (a*b) Speed.S) := by
  have t := div_hi (a*b) (by decide : 0 < Speed.S)
  rw [castS,Nat.cast_mul] at t
  unfold w
  have := pos
  field_simp
  linarith only [t]

theorem inv_lo (h : C < a) : w (Speed.S*Speed.S/(a-C)) ≤ (v a)⁻¹ := by
  have t := div_lo (Speed.S*Speed.S) (a-C)
  rw [Nat.cast_mul,castS] at t
  rw [← w_eq h.le]
  have hp := w_pos (show 0 < a-C by omega)
  rw [← one_div,le_div_iff₀ hp]
  unfold w
  have := pos
  field_simp
  linarith only [t]

theorem inv_hi (h : C < a) : (v a)⁻¹ ≤ w (above (Speed.S*Speed.S) (a-C)) := by
  have t := div_hi (Speed.S*Speed.S) (show 0 < a-C by omega)
  rw [Nat.cast_mul,castS] at t
  rw [← w_eq h.le]
  have hp := w_pos (show 0 < a-C by omega)
  rw [← one_div,div_le_iff₀ hp]
  unfold w
  have := pos
  field_simp
  linarith only [t]

theorem ratio_lo (hp : 0 < b) (h : 0 < ratio a b) :
    v (ratio a b) ≤ v a / w b := by
  let z := a*Speed.S + C*b-C*Speed.S
  have he : 0 < z := by
    by_contra! h0
    have hz : z = 0 := by omega
    change 0 < z / b at h
    simp [hz] at h
  have t := div_lo z b
  change (ratio a b:ℝ)*b ≤ ((a*Speed.S + C*b-C*Speed.S:ℕ):ℝ) at t
  rw [cast_sub he,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,castS] at t
  rw [le_div_iff₀ (w_pos hp)]
  unfold v w
  have := pos
  field_simp
  linarith only [t]

theorem ratio_hi (ha : 0 < opp a) (hp : 0 < b) (h : 0 < ratio (opp a) b) :
    v a / w b ≤ v (ratioUp a b) := by
  have g := ratio_lo hp h
  rw [opp_lo ha,neg_div] at g
  apply le_trans _ (opp_hi (ratio (opp a) b))
  simpa only [neg_neg] using neg_le_neg g

theorem half_lo (a : ℕ) : v (Nat.shiftRight (Nat.add a C) 1) ≤ v a/2 := by
  change v ((a+C)/2) ≤ _
  have t := div_lo (a+C) 2
  rw [Nat.cast_add,Nat.cast_ofNat] at t
  unfold v
  have := pos
  field_simp
  linarith only [t]
theorem half_hi (a : ℕ) : v a/2 ≤ v (Nat.shiftRight (Nat.add a (Nat.add C 1)) 1) := by
  change _ ≤ v ((a+(C+1))/2)
  rw [← add_assoc]
  have t := div_hi (a+C) (show 0 < 2 by decide)
  rw [Nat.cast_add,Nat.cast_ofNat] at t
  change (a:ℝ)+C ≤ (((a+C+1)/2:ℕ):ℝ)*2 at t
  unfold v
  have := pos
  field_simp
  linarith only [t]
end
end T31.Fix
