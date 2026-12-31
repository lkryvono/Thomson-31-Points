module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option Elab.async false
namespace T31.One
noncomputable section

/-- S is a positive common scale and C is the bias of the radicand. The
    bounds l and u on the square root are unbiased. -/
theorem root_enclosure {S C a b l u : ℕ} {x : ℝ} (pos : 0 < S)
    (lo : l*l + C*S ≤ a*S) (hi : b*S ≤ u*u + C*S)
    (hx : ((a:ℝ)-C)/S ≤ x) (hy : x ≤ ((b:ℝ)-C)/S) :
    0 ≤ x ∧ (l:ℝ)/S ≤ Real.sqrt x ∧ Real.sqrt x ≤ (u:ℝ)/S := by
  have ps : 0 < (S:ℝ) := by exact_mod_cast pos
  have a1 : (l:ℝ)*l + C*(S:ℝ) ≤ a*(S:ℝ) := by exact_mod_cast lo
  have a2 : (b:ℝ)*S ≤ u*(u:ℝ)+C*(S:ℝ) := by exact_mod_cast hi
  have l2 : ((l:ℝ)/S)^2 ≤ x := by
    refine le_trans ?_ hx
    field_simp
    linarith only [a1]
  have u2 : x ≤ ((u:ℝ)/S)^2 := by
    refine le_trans hy ?_
    field_simp
    linarith only [a2]
  have nx := le_trans (sq_nonneg _) l2
  exact ⟨nx,(Real.le_sqrt (by positivity) nx).mpr l2,(Real.sqrt_le_iff.mpr ⟨by positivity,u2⟩)⟩

theorem floor_root {S C a b l u : ℕ} {x : ℝ} (pos : 0 < S) (bias : C ≤ a)
    (lo : l*l ≤ (a-C)*S) (hi : (b-C)*S < (u+1)*(u+1))
    (hx : ((a:ℝ)-C)/S ≤ x) (hy : x ≤ ((b:ℝ)-C)/S) :
    0 ≤ x ∧ (l:ℝ)/S ≤ Real.sqrt x ∧ Real.sqrt x ≤ (u+1:ℝ)/S := by
  have h : b*S ≤ (b-C)*S + C*S := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have r := root_enclosure (C:=C) pos
    ((Nat.add_le_add_right lo (C*S)).trans_eq (by rw [← add_mul,Nat.sub_add_cancel bias]))
    (h.trans (Nat.add_le_add_right hi.le _)) hx hy
  push_cast at r
  exact r
end
end T31.One
