module
public import T31.Corr16
public import T31.Vtx16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Δ Δ_eq)
noncomputable section

def denom (n d u : ℕ) := if Nat.ble C n then d else u
def Mark.divide (m : Mark) (d u : ℕ) : Mark :=
  let b := denom m.code d u
  ⟨ratioUp m.code b,m.ok && Nat.blt 0 (opp m.code) && Nat.blt 0 (ratio (opp m.code) b)⟩
variable {d u n : ℕ} {a b : ℝ} {m : Mark}

theorem denom_le (hd : 0 < d) (h : w d ≤ b) (g : b ≤ w u) (n : ℕ) :
    0 < denom n d u ∧ v n / b ≤ v n / w (denom n d u) := by
  have hb := (w_pos hd).trans_le h
  have hu : 0 < u := by
    by_contra! e
    have e0 := Nat.eq_zero_of_le_zero e
    rw [e0,w,Nat.cast_zero,zero_div] at g
    exact hb.not_ge g
  simp only [denom,Nat.ble_eq]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  split
  · exact ⟨hd,mul_le_mul_of_nonneg_left (inv_anti₀ (w_pos hd) h) (nonneg (by assumption))⟩
  · exact ⟨hu,mul_le_mul_of_nonpos_left (inv_anti₀ hb g) (nonpos (by omega))⟩

theorem High.divide (k : High m a) (hd : 0 < d) (h : w d ≤ b) (g : b ≤ w u) :
    High (m.divide d u) (a / b) := by
  intro o
  simp only [Mark.divide,Bool.and_eq_true,Nat.blt_eq] at o ⊢
  obtain ⟨⟨ok,opp⟩,q⟩ := o
  obtain ⟨p,z⟩ := denom_le hd h g m.code
  exact (div_le_div_of_nonneg_right (k ok) ((w_pos hd).trans_le h).le).trans
    (z.trans (ratio_hi opp p q))

theorem Root.upper {x y z : ℝ} (k : Root d u (Δ x y z)) (hx : y^2 < 1) :
    Real.sqrt (Δ x y z) ≤ w (mn Speed.S (u+1)) := by
  rw [min_eq]
  rcases min_choice Speed.S (u+1) with a|a
  · rw [a,w,castS,div_self pos.ne']
    apply Real.sqrt_le_one.mpr
    rw [Δ_eq]
    nlinarith only [sq_nonneg (x-y*z),mul_nonneg (sub_pos.mpr hx).le (sq_nonneg z),sq_nonneg y]
  · rw [a]
    exact k.2.2.2
end
end T31.Fix
