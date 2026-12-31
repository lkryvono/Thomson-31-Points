module
public import Mathlib.Data.Finset.DenselyOrdered
public import T31.TwoFourEnergy
public import T31.HullCounts

@[expose] public section
noncomputable section
namespace T31.Two
open Finset T31.CaseGeometry Zonal
open scoped RealInnerProductSpace

theorem normal_part {x y n z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hn : ‖n‖ = 1) (hz : ‖z‖ = 1)
    (nx : ⟪n, x⟫ = 0) (ny : ⟪n, y⟫ = 0) :
    (1 - ⟪x, y⟫ ^ 2) * (1 - ⟪n, z⟫ ^ 2) = ⟪x, z⟫ ^ 2 + ⟪y, z⟫ ^ 2 - 2 * ⟪x, y⟫ * ⟪x, z⟫ * ⟪y, z⟫ := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := !![x 0, x 1, x 2, 0; y 0, y 1, y 2, 0; n 0, n 1, n 2, 0; z 0, z 1, z 2, 0]
  have d0 : M.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 3 (by intro i; fin_cases i <;> rfl)
  have G : M * M.transpose = !![1, ⟪x, y⟫, 0, ⟪x, z⟫; ⟪x, y⟫, 1, 0, ⟪y, z⟫; 0, 0, 1, ⟪n, z⟫; ⟪x, z⟫, ⟪y, z⟫, ⟪n, z⟫, 1] := by
    have xx := real_inner_self_eq_norm_sq x
    have yy := real_inner_self_eq_norm_sq y
    have nn := real_inner_self_eq_norm_sq n
    have zz := real_inner_self_eq_norm_sq z
    rw [hx, point_dot] at xx
    rw [hy, point_dot] at yy
    rw [hn, point_dot] at nn
    rw [hz, point_dot] at zz
    rw [point_dot] at nx ny
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_four, point_dot] <;> linarith
  have := congrArg Matrix.det G
  rw [Matrix.det_mul, d0, zero_mul] at this
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at this
  linarith

/-- The normal component of a point in terms of `x = u + v - 1 - t`, with `q` the square of the chord. -/
theorem normal_sq {t u v w q x : ℝ} (h : (1 - t ^ 2) * (1 - w ^ 2) = u ^ 2 + v ^ 2 - 2 * t * u * v)
    (hq : q = 2 - 2 * t) (hx : x = u + v - 1 - t) (q0 : 0 < q) (q4 : q < 4) :
    w ^ 2 = q / 4 - x - x ^ 2 / (4 - q) - (u - v) ^ 2 / q := by
  have q4' : 4 - q ≠ 0 := by linarith
  have e : (4 - q) * q * (1 - w ^ 2) = 4 * (u ^ 2 + v ^ 2 - 2 * t * u * v) := by rw [← h, hq]; ring
  field_simp
  have t' : t = 1 - q / 2 := by linarith
  subst hx t'
  linear_combination -4 * e

theorem exposed_or {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) (i j : Label) :
    ∃ n : V, ‖n‖ = 1 ∧ ⟪n, Y i⟫ = 0 ∧ ⟪n, Y j⟫ = 0 ∧
      ((∃ (m : V) (d : ℝ), ⟪m, Y i⟫ = d ∧ ⟪m, Y j⟫ = d ∧ ∀ z, z ≠ i → z ≠ j → ⟪m, Y z⟫ < d) ∨
      (∃ z, z ≠ i ∧ z ≠ j ∧ ⟪n, Y z⟫ = 0 ∧ 0 ≤ ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫) ∨
      ∃ z z', z ≠ z' ∧ z ≠ i ∧ z ≠ j ∧ z' ≠ i ∧ z' ≠ j ∧ 0 < ⟪n, Y z⟫ ∧ ⟪n, Y z'⟫ < 0 ∧
        0 ≤ (⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫) * |⟪n, Y z'⟫| + (⟪Y i, Y z'⟫ + ⟪Y j, Y z'⟫ - 1 - ⟪Y i, Y j⟫) * |⟪n, Y z⟫|) := by
  classical
  obtain ⟨v, v0, vi, vj⟩ := orthogonal_two (Y i) (Y j)
  have nv := norm_pos_iff.mpr v0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne']
  · rw [real_inner_smul_left, vi, mul_zero]
  · rw [real_inner_smul_left, vj, mul_zero]
  have ni : ⟪‖v‖⁻¹ • v, Y i⟫ = 0 := by rw [real_inner_smul_left, vi, mul_zero]
  have nj : ⟪‖v‖⁻¹ • v, Y j⟫ = 0 := by rw [real_inner_smul_left, vj, mul_zero]
  generalize ‖v‖⁻¹ • v = n at ni nj ⊢
  set x : Label → ℝ := fun z => ⟪Y i, Y z⟫ + ⟪Y j, Y z⟫ - 1 - ⟪Y i, Y j⟫ with hx
  set w : Label → ℝ := fun z => ⟪n, Y z⟫ with hw
  by_contra no
  simp only [not_or, not_exists] at no
  obtain ⟨no1, no2, no3⟩ := no
  let I : Finset Label := {i, j}ᶜ
  have mI : ∀ z, z ∈ I ↔ z ≠ i ∧ z ≠ j := fun z => by simp [I]
  obtain ⟨l, h1, h2⟩ : ∃ l : ℝ, (∀ a ∈ (I.filter fun z => w z < 0).image fun z => x z / |w z|, a < l) ∧
      ∀ b ∈ (I.filter fun z => 0 < w z).image fun z => -(x z / |w z|), l < b := by
    refine Finset.exists_between' _ _ ?_
    intro a ha b hb
    obtain ⟨z', hz', rfl⟩ := mem_image.mp ha
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hb
    obtain ⟨iz', wz'⟩ := mem_filter.mp hz'
    obtain ⟨iz, wz⟩ := mem_filter.mp hz
    by_contra c
    have zz : z ≠ z' := by rintro rfl; exact lt_asymm wz wz'
    refine no3 z z' ⟨zz, ((mI z).mp iz).1, ((mI z).mp iz).2, ((mI z').mp iz').1, ((mI z').mp iz').2, wz, wz', ?_⟩
    have p := abs_pos.mpr wz.ne'
    have p' := abs_pos.mpr wz'.ne
    have c : 0 ≤ x z / |w z| + x z' / |w z'| := by linarith [not_lt.mp c]
    have e : x z * |w z'| + x z' * |w z| = (x z / |w z| + x z' / |w z'|) * (|w z| * |w z'|) := by field_simp
    change 0 ≤ x z * |w z'| + x z' * |w z|
    rw [e]
    positivity
  refine no1 (Y i + Y j + l • n) (1 + ⟪Y i, Y j⟫) ⟨?_, ?_, ?_⟩
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, ni, real_inner_self_eq_norm_sq, hy, real_inner_comm]; ring
  · rw [inner_add_left, inner_add_left, real_inner_smul_left, nj, real_inner_self_eq_norm_sq, hy]; ring
  · intro z zi zj
    have iz := (mI z).mpr ⟨zi, zj⟩
    suffices x z + l * w z < 0 by
      rw [inner_add_left, inner_add_left, real_inner_smul_left]
      simp only [hx, hw] at this
      linarith
    rcases lt_trichotomy (w z) 0 with c | c | c
    · have := h1 _ (mem_image.mpr ⟨z, mem_filter.mpr ⟨iz, c⟩, rfl⟩)
      rw [div_lt_iff₀ (abs_pos.mpr c.ne), abs_of_neg c] at this
      linarith
    · rw [c, mul_zero, add_zero]
      by_contra k
      exact no2 z ⟨zi, zj, c, not_lt.mp k⟩
    · have := h2 _ (mem_image.mpr ⟨z, mem_filter.mpr ⟨iz, c⟩, rfl⟩)
      have := neg_lt_neg this
      rw [neg_neg, div_lt_iff₀ (abs_pos.mpr c.ne'), abs_of_pos c] at this
      linarith

end T31.Two

-- The local theorem audit includes private lemmas.
