module
public import T31.TwoPairScal
public import T31.Geometry31

@[expose] public section
noncomputable section
namespace T31.Two
open Finset Zonal
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
theorem marks_gain {Y : Config} (hY : minimizes Y) {i j : Label} (hij : i ≠ j)
    (N : ℕ) (hN : N < 22) (p : ℕ → ℝ) (g : Label → Label → ℝ) (gg : 0 ≤ ∑ a ∈ ({i, j} : Finset Label)ᶜ, ∑ b ∈ (({i, j} : Finset Label)ᶜ).erase a, g a b)
    (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ + g i j ≤ ‖Y i - Y j‖⁻¹)
    (h : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ) (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ ∀ k, h l k = 0))
    (c : ℝ) (h0 : -1 < ⟪Y i, Y j⟫) {θ : ℝ} (hc : Real.cos θ = ⟪Y i, Y j⟫) (hs0 : 0 < Real.sin θ) :
    (1 + c * (1 + ⟪Y i, Y j⟫)) * ‖Y i - Y j‖⁻¹ + 29 / 2 * (29 * p 0 - ∑ l ∈ range (N+1), p l) -
      1 / 2 * (∑ l ∈ Icc 1 N, ρ l *
        ∑ k ∈ range 4, ∑ j ∈ range 4, h l k * h l j * gram l (leg.getD l []) θ k j) +
      ∑ z ∈ ({i, j} : Finset Label)ᶜ, freeTerm N h c ⟪Y i, Y j⟫ ⟪Y i, Y z⟫ ⟪Y j, Y z⟫
        ‖Y i - Y z‖ ‖Y j - Y z‖ ≤ energy Y := by
  have hy := hY.1.2
  have h1 : ⟪Y i, Y j⟫ < 1 := by
    rw [inner_eq_chord hy]
    have : 0 < ‖Y i - Y j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hY.1.1.ne hij))
    nlinarith [sq_pos_of_pos this]
  obtain ⟨θ', e, e', f⟩ := exists_frame (hy i) (hy j) h0 h1
  have cs : Real.cos θ' = Real.cos θ := by rw [f.c, hc]
  have ss : Real.sin θ' = Real.sin θ := by
    have a := Real.sin_sq_add_cos_sq θ
    have b := Real.sin_sq_add_cos_sq θ'
    rw [cs] at b
    have := f.s
    nlinarith
  have gg : ∀ l k j, gram l (leg.getD l []) θ' k j = gram l (leg.getD l []) θ k j := by
    intro l k j; simp only [gram, cv, cs, ss]
  have E := free_energy hy (({i, j} : Finset Label)ᶜ) N p
    (bothShift h (Y i) (Y j) e e' (Real.sin θ'))
    (fun l => ρ l * ∑ k ∈ range 4, ∑ j ∈ range 4, h l k * h l j * gram l (leg.getD l []) θ k j)
    (by
      intro l hl
      have q := isLeg_leg l (by have := (mem_Icc.mp hl).2; omega)
      have n := bothShift_norm h f l q
      simp only [gg] at n
      rcases (hρ l hl).2 with a | a
      · rw [← n]; exact pays_of (hρ l hl).1 a _
      · have z : bothShift h (Y i) (Y j) e e' (Real.sin θ') l = 0 := by simp [bothShift, a]
        have z' : (ρ l * ∑ k ∈ range 4, ∑ j ∈ range 4, h l k * h l j * gram l (leg.getD l []) θ k j) = 0 := by
          simp [a]
        beta_reduce
        rw [z, z']; exact pays_zero (hρ l hl).1)
    g hp
  have S := energy_split Y {i, j}
  have F := congrArg (c * ·) (pair_force hY hij)
  simp only [mul_zero] at F
  have m : ∑ a ∈ ({i, j} : Finset Label), ∑ b ∈ ({i, j} : Finset Label), ‖Y a - Y b‖⁻¹ =
      2 * ‖Y i - Y j‖⁻¹ := by
    rw [sum_pair hij, sum_pair hij, sum_pair hij, norm_sub_rev (Y j) (Y i)]; simp; ring
  have T : ∑ z ∈ ({i, j} : Finset Label)ᶜ, freeTerm N h c ⟪Y i, Y j⟫ ⟪Y i, Y z⟫ ⟪Y j, Y z⟫
        ‖Y i - Y z‖ ‖Y j - Y z‖ =
      (∑ b ∈ ({i, j} : Finset Label)ᶜ, ∑ a ∈ ({i, j} : Finset Label), ‖Y a - Y b‖⁻¹) +
      (∑ z ∈ ({i, j} : Finset Label)ᶜ, ∑ l ∈ Icc 1 N,
        ⟪bothShift h (Y i) (Y j) e e' (Real.sin θ') l, feat l (Y z)⟫) +
      c * ∑ z ∈ ({i, j} : Finset Label)ᶜ,
        ((⟪Y j, Y z⟫ - ⟪Y i, Y j⟫ * ⟪Y i, Y z⟫) * (‖Y i - Y z‖⁻¹)^3 +
          (⟪Y i, Y z⟫ - ⟪Y i, Y j⟫ * ⟪Y j, Y z⟫) * (‖Y j - Y z‖⁻¹)^3) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp only [sum_pair hij, bothShift_eval h f (hy z), freeTerm, pull, ← sum_add_distrib, mul_add]
  rw [T]
  rw [others_card hij] at E
  rw [m] at S
  push_cast at E
  rw [mul_add] at F
  linarith

theorem pair_gain {X H : ℤ} {n : ℕ} {D : PairData} {G : Grid} {cuts : List ℤ}
    (hsc : pairScal X H n D cuts = true) (hf : ∀ m < 5, pairFree G D m = true) (he : 2 * G.d < G.e)
    {Y : Config} (hY : minimizes Y)
    {i j : Label} (g : Label → Label → ℝ) (gg : 0 ≤ ∑ a ∈ ({i, j} : Finset Label)ᶜ, ∑ b ∈ (({i, j} : Finset Label)ᶜ).erase a, g a b)
    (hp : ∀ i j, i ≠ j → hs 17 (pv D) ⟪Y i, Y j⟫ + g i j ≤ ‖Y i - Y j‖⁻¹) (hij : i ≠ j)
    (h0 : -1 < ⟪Y i, Y j⟫) (ha : (D.a : ℝ) ≤ D.Dt * ⟪Y i, Y j⟫) (hb : D.Dt * ⟪Y i, Y j⟫ ≤ D.b)
    (hz : ∀ z, z ≠ i → z ≠ j → ((G.a1 : ℝ) ≤ G.d * ‖Y i - Y z‖ ∧ (G.a2 : ℝ) ≤ G.d * ‖Y j - Y z‖) ∨
      ((G.a1 : ℝ) ≤ G.d * ‖Y j - Y z‖ ∧ (G.a2 : ℝ) ≤ G.d * ‖Y i - Y z‖)) : U < energy Y := by
  obtain ⟨hS, hR, hT, hL, hm, hE, hD, hρ, hq⟩ := pairScal_sound hsc
  have hy := hY.1.2
  have d0 : 0 < ‖Y i - Y j‖ := chord_pos hY.1 hij
  have te : ⟪Y i, Y j⟫ = 1 - ‖Y i - Y j‖ ^ 2 / 2 := inner_eq_chord hy i j
  have t1 : ⟪Y i, Y j⟫ < 1 := by rw [te]; nlinarith [sq_pos_of_pos d0]
  have hc : Real.cos (Real.arccos ⟪Y i, Y j⟫) = ⟪Y i, Y j⟫ := Real.cos_arccos h0.le t1.le
  have hs0 : 0 < Real.sin (Real.arccos ⟪Y i, Y j⟫) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr t1) (Real.arccos_lt_pi.mpr h0)
  have ta : 0 ≤ xa D ⟪Y i, Y j⟫ := by rw [xa]; linarith
  have tb : 0 ≤ xb D ⟪Y i, Y j⟫ := by rw [xb]; linarith
  obtain ⟨c0, q⟩ := hq _ _ ta tb hc
  have T := marks_gain hY hij 17 (by norm_num) (pv D) g gg hp (shv D ⟪Y i, Y j⟫) (rhv D)
    (fun l hl => ⟨(hρ l hl).1, (hρ l hl).2.imp id fun a => a _⟩) (fcv D ⟪Y i, Y j⟫) h0 hc hs0
  have m0 : (0 : ℝ) < D.mu / D.E := div_pos (Int.cast_pos.mpr hm) (Int.cast_pos.mpr hE)
  have tan := tangent_inv d0 m0
  rw [← te] at tan
  have co : 0 ≤ 1 + fcv D ⟪Y i, Y j⟫ * (1 + ⟪Y i, Y j⟫) := by nlinarith
  have tan := mul_le_mul_of_nonneg_left tan co
  have F : ∀ z ∈ ({i, j} : Finset Label)ᶜ, -kpv D ⟪Y i, Y j⟫ ≤ freeTerm 17 (shv D ⟪Y i, Y j⟫) (fcv D ⟪Y i, Y j⟫)
      ⟪Y i, Y j⟫ ⟪Y i, Y z⟫ ⟪Y j, Y z⟫ ‖Y i - Y z‖ ‖Y j - Y z‖ := by
    intro z hz'
    have zi : z ≠ i := by rintro rfl; simp at hz'
    have zj : z ≠ j := by rintro rfl; simp at hz'
    have r0 := chord_pos hY.1 zi.symm
    have s0 := chord_pos hY.1 zj.symm
    have up : ∀ w, (G.d : ℝ) * ‖Y w - Y z‖ < G.e := by
      intro w
      have a := chord_le hy w z
      have b : (2 * G.d : ℝ) < G.e := by exact_mod_cast he
      have : (G.d : ℝ) * ‖Y w - Y z‖ ≤ G.d * 2 := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)
      linarith
    rw [inner_eq_chord hy i z, inner_eq_chord hy j z]
    rcases hz z zi zj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := free_point hf hD hS hT hL ta tb r0 s0 h1 (up i) h2 (up j)
      linarith
    · have := free_point hf hD hS hT hL ta tb s0 r0 h1 (up j) h2 (up i)
      rw [freeTerm_symm] at this
      linarith
  have F := sum_le_sum F
  rw [sum_const, others_card hij, nsmul_eq_mul] at F
  push_cast at F
  linarith

end T31.Two
