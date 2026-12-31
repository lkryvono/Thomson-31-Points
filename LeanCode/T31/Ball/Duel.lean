module
public import T31.Ball.Force

@[expose] public section
-- Adapted from T28 for arbitrary cardinality.
namespace T31.Ball
open Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {n : ℕ}

theorem sharp {X Y : Config n} (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) (i j : Fin n) :
    (‖Y i - Y j‖^2 - chord X i j ^ 2)^2 ≤ 4 * (8 - chord X i j ^ 2 - ‖Y i - Y j‖^2) *
      (‖(Y-X) i‖^2 + ‖(Y-X) j‖^2 - ‖(Y-X) i - (Y-X) j‖^2 / 2) := by
  let a := X i + X j
  let b := Y i + Y j
  have A : ‖a‖ ^ 2 = 4 - chord X i j ^ 2 := by
    unfold a chord
    rw [norm_add_sq_real, norm_sub_sq_real, hx, hx]
    ring
  have B : ‖b‖ ^ 2 = 4 - ‖Y i - Y j‖ ^ 2 := by
    unfold b
    rw [norm_add_sq_real, norm_sub_sq_real, hy, hy]
    ring
  have C : ⟪b-a,b+a⟫ = -(‖Y i - Y j‖^2 - chord X i j ^ 2) := by
    rw [inner_sub_left, inner_add_right b b a, inner_add_right a b a, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm a b, A, B]
    ring
  have D : ‖b-a‖ ^ 2 = 2 * (‖(Y-X) i‖^2 + ‖(Y-X) j‖^2 - ‖(Y-X) i - (Y-X) j‖^2 / 2) := by
    rw [show b-a = (Y-X) i + (Y-X) j by unfold b a; simp only [Pi.sub_apply]; abel,
      norm_add_sq_real, norm_sub_sq_real]
    ring
  have M : ‖b+a‖ ^ 2 ≤ 2*(8 - chord X i j ^ 2 - ‖Y i - Y j‖^2) := by
    have e := norm_sub_sq_real b a
    rw [norm_add_sq_real]
    linarith only [A,B,e,sq_nonneg ‖b-a‖]
  have e := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (b-a) (b+a)) 2
  rw [sq_abs, C, neg_sq, mul_pow] at e
  apply e.trans
  apply (mul_le_mul_of_nonneg_left M (sq_nonneg ‖b-a‖)).trans
  rw [D]
  exact le_of_eq (by ring)
def PosOK (X : Config n) (w : Fin n → Fin n → Fin 11 → ℝ) (R2 : ℝ) (hi : Fin n → Fin n → ℝ) : Prop :=
  ∀ d : Config n, (∀ i, ‖X i + d i‖ = 1) → Gauge X d → 0 < mass d → mass d ≤ R2 →
    (∀ i j, i < j → ‖X i - X j + (d i - d j)‖ ≤ hi i j) → 0 < polSum X w d

/-- The comparison of two stationary configurations. -/
theorem duel {X Y : Config n} (hX : admissible X) (hY : admissible Y) (sx : stationary X) (sy : stationary Y)
    (g : Gauge X (Y - X)) {γ R2 : ℝ} (hγ : -(1 / 2) < γ) (hR : mass (Y - X) ≤ R2) (h0 : 0 < mass (Y - X))
    (w : Fin n → Fin n → Fin 11 → ℝ) {lo hi : Fin n → Fin n → ℝ}
    (slots : ∀ i j, i < j → lo i j ≤ chord Y i j ∧ chord Y i j ≤ hi i j ∧ SlotOK γ R2 (w i j) (chord X i j) (lo i j) (hi i j))
    (pos : PosOK X w R2 hi) : energy X < energy Y := by
  have P := pos (Y - X) (fun i => by rw [Pi.sub_apply, add_sub_cancel]; exact hY.2 i) g h0 hR fun i j hij => by
    have h := (slots i j hij).2.1
    rwa [chord, show Y i - Y j = X i - X j + ((Y - X) i - (Y - X) j) by simp only [Pi.sub_apply]; abel] at h
  have id := force_identity hX.2 hY.2 sx sy γ
  set d := Y - X with hd
  have low : polSum X w d ≤ (1 + 2 * γ) * (energy Y - energy X) := by
    rw [id]
    refine pairSum_le fun i j hij => ?_
    obtain ⟨h1, h2, sl⟩ := slots i j hij
    have vy : Y i - Y j = (X i - X j) + (d i - d j) := by rw [hd]; simp only [Pi.sub_apply]; abel
    have two : ‖d i‖ ^ 2 + ‖d j‖ ^ 2 ≤ mass d := by
      rw [mass, ← sum_pair hij.ne (f := fun k => ‖d k‖ ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have par : ‖d i - d j‖ ^ 2 ≤ 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ (d i) (d j)
      nlinarith [mul_self_nonneg ‖d i + d j‖]
    have e : ‖Y i - Y j‖ ^ 2 = ‖X i - X j‖ ^ 2 + 2 * ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
      rw [vy, norm_add_sq_real]
    have tri : (‖Y i - Y j‖ - ‖X i - X j‖) ^ 2 ≤ ‖d i - d j‖ ^ 2 := by
      have t := abs_norm_sub_norm_le (Y i - Y j) (X i - X j)
      rw [vy, add_sub_cancel_left, ← vy] at t
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) t 2
    have B := sl ‖Y i - Y j‖ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2) (norm_pos_iff.mpr (sub_ne_zero.mpr (hY.1.ne hij.ne))) h1 h2 tri
      (by linarith) (by linarith) (sharp hX.2 hY.2 i j)
    have ep : (‖Y i - Y j‖ ^ 2 - chord X i j ^ 2 - ‖d i - d j‖ ^ 2) / 2 = ⟪X i - X j, d i - d j⟫ := by
      rw [e, chord]; ring
    rw [ep] at B
    refine B.trans (le_of_eq ?_)
    have ip : ⟪Y i - Y j, d i - d j⟫ = ⟪X i - X j, d i - d j⟫ + ‖d i - d j‖ ^ 2 := by
      rw [vy, inner_add_left, real_inner_self_eq_norm_sq]
    rw [ip, truth, chord, sub_add_cancel]
  have h2 : 0 < energy Y - energy X := (mul_pos_iff_of_pos_left (by linarith)).mp (lt_of_lt_of_le P low)
  linarith

/-! ### Relabelling and orthogonal maps -/

theorem pairSum_two {f : Fin n → Fin n → ℝ} (hf : ∀ i j, f i j = f j i) :
    2 * pairSum f = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
  have a : pairSum f = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [pairSum, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf]
  rw [two_mul]
  nth_rewrite 2 [a]
  rw [pairSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

theorem pairSum_perm {f : Fin n → Fin n → ℝ} (hf : ∀ i j, f i j = f j i) (σ : Equiv.Perm (Fin n)) :
    pairSum (fun i j => f (σ i) (σ j)) = pairSum f := by
  have a := pairSum_two hf
  have b := pairSum_two (f := fun i j => f (σ i) (σ j)) fun i j => hf _ _
  have c : (∑ i, ∑ j, if i ≠ j then f (σ i) (σ j) else 0) = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, if i ≠ j then f i j else 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then f (σ i) j else 0)]
    exact sum_congr rfl fun j _ => by simp only [ne_eq, σ.injective.eq_iff]
  linarith

theorem energy_perm (Y : Config n) (σ : Equiv.Perm (Fin n)) : energy (Y ∘ σ) = energy Y :=
  pairSum_perm (f := fun i j => (‖Y i - Y j‖)⁻¹) (fun i j => by rw [norm_sub_rev]) σ

theorem gram_perm (X Y : Config n) (σ : Equiv.Perm (Fin n)) : gram (X ∘ σ) (Y ∘ σ) = gram X Y :=
  pairSum_perm (f := fun i j => (⟪Y i, Y j⟫ - ⟪X i, X j⟫) ^ 2)
    (fun i j => by rw [real_inner_comm, real_inner_comm (X j)]) σ

theorem stationary_perm {Y : Config n} (h : stationary Y) (σ : Equiv.Perm (Fin n)) : stationary (Y ∘ σ) := fun i =>
  (Equiv.sum_comp σ fun j => (‖Y (σ i) - Y j‖⁻¹) ^ 3 • (Y j - ⟪Y (σ i), Y j⟫ • Y (σ i))).trans (h (σ i))

theorem stationary_map {Y : Config n} (h : stationary Y) (Q : V ≃ₗᵢ[ℝ] V) : stationary (Q ∘ Y) := fun i => by
  have e := congrArg Q (h i)
  rw [map_sum, map_zero] at e
  rw [← e]
  refine sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, map_smul, map_sub, Q.inner_map_map, ← Q.norm_map (Y i - Y j)]

theorem chord_map (Y : Config n) (Q : V ≃ₗᵢ[ℝ] V) (i j : Fin n) : chord (Q ∘ Y) i j = chord Y i j := by
  simp only [chord, Function.comp_apply, ← map_sub, Q.norm_map]

theorem energy_map (Y : Config n) (Q : V ≃ₗᵢ[ℝ] V) : energy (Q ∘ Y) = energy Y :=
  pairSum_congr fun i j _ => congrArg _ (chord_map Y Q i j)

end
end T31.Ball
