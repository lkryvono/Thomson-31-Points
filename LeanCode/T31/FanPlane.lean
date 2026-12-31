module
public import T31.HullCounts

@[expose] public section

/-! Vectors at a point inside a spherical triangle. The three directions to the corners are positively
dependent, so the three sums of two of them have total length at most 3. No angle occurs. -/

namespace T31.Fan
open scoped RealInnerProductSpace
noncomputable section

theorem three_le {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (e : p ^ 2 + q ^ 2 + r ^ 2 + p * q * r = 4) : p + q + r ≤ 3 := by
  have pq := mul_nonneg hp hq
  have r2 : r ≤ 2 := by nlinarith [mul_nonneg pq hr, sq_nonneg p, sq_nonneg q]
  have h1 : p * q ≤ 2 - r := by
    have : p * q * (2 + r) ≤ (2 - r) * (2 + r) := by nlinarith [sq_nonneg (p - q)]
    exact le_of_mul_le_mul_right this (by linarith)
  have h2 : (p + q) ^ 2 ≤ (3 - r) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr r2), sq_nonneg (r - 1)]
  have h3 := abs_le_abs_of_sq_le_sq h2
  rw [abs_of_nonneg (add_nonneg hp hq), abs_of_nonneg (by linarith)] at h3
  linarith
where
  abs_le_abs_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) : |x| ≤ |y| := sq_le_sq.mp h

theorem pair_sums {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) {x y z : ℝ}
    (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : x • a + y • b + z • c = 0) :
    ‖a + b‖ + ‖b + c‖ + ‖c + a‖ ≤ 3 := by
  set A := ⟪b, c⟫ with hA
  set B := ⟪c, a⟫ with hB
  set C := ⟪a, b⟫ with hC
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have cc : ⟪c, c⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
  have e1 : x + y * C + z * B = 0 := by
    have h := congrArg (fun v => ⟪a, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, aa] at h
    rw [real_inner_comm c a] at h; linarith
  have e2 : x * C + y + z * A = 0 := by
    have h := congrArg (fun v => ⟪b, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, bb] at h
    rw [real_inner_comm a b] at h; linarith
  have e3 : x * B + y * A + z = 0 := by
    have h := congrArg (fun v => ⟪c, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, cc] at h
    rw [real_inner_comm b c] at h; linarith
  have gram : 1 + 2 * A * B * C - A ^ 2 - B ^ 2 - C ^ 2 = 0 := by
    have h : x * (1 + 2 * A * B * C - A ^ 2 - B ^ 2 - C ^ 2) = 0 := by
      linear_combination (1 - A ^ 2) * e1 - C * (e2 - A * e3) - B * (e3 - A * e2)
    exact (mul_eq_zero.mp h).resolve_left x0.ne'
  have bound (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ ⟪u, v⟫ := by
    have := (abs_le.mp (abs_real_inner_le_norm u v)).1
    rw [hu, hv] at this; linarith
  have A1 := bound b c hb hc
  have B1 := bound c a hc ha
  have C1 := bound a b ha hb
  have tri : x - y - z ≤ 0 := by nlinarith
  have S0 : 1 + (A + B + C) ≤ 0 := by
    have h : x * (1 + (A + B + C)) = (x - y - z) * (1 + A) := by linear_combination e2 + e3
    have h' : x * (1 + (A + B + C)) ≤ 0 := h ▸ mul_nonpos_of_nonpos_of_nonneg tri (by linarith)
    exact nonpos_of_mul_nonpos_right h' x0
  have p2 : ‖a + b‖ ^ 2 = 2 + 2 * C := by rw [norm_add_sq_real, ha, hb]; ring
  have q2 : ‖b + c‖ ^ 2 = 2 + 2 * A := by rw [norm_add_sq_real, hb, hc]; ring
  have r2 : ‖c + a‖ ^ 2 = 2 + 2 * B := by rw [norm_add_sq_real, hc, ha]; ring
  apply three_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have prod : ‖a + b‖ * ‖b + c‖ * ‖c + a‖ = -(2 + 2 * (A + B + C)) := by
    have sq : (‖a + b‖ * ‖b + c‖ * ‖c + a‖) ^ 2 = (-(2 + 2 * (A + B + C))) ^ 2 := by
      rw [mul_pow, mul_pow, p2, q2, r2]
      linear_combination 4 * gram
    exact (pow_left_inj₀ (by positivity) (by linarith) two_ne_zero).mp sq
  rw [p2, q2, r2, prod]; ring

/-- Component orthogonal to `l`. -/
def perp (l v : V) : V := v - ⟪l, v⟫ • l
/-- Direction of `v` seen from `l`. -/
def hat (l v : V) : V := ‖perp l v‖⁻¹ • perp l v

variable {l : V} (hl : ‖l‖ = 1)
include hl

theorem perp_inner (v w : V) : ⟪perp l v, perp l w⟫ = ⟪v, w⟫ - ⟪l, v⟫ * ⟪l, w⟫ := by
  have ll : ⟪l, l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl]; norm_num
  simp only [perp, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, ll,
    real_inner_comm l v]
  ring

theorem perp_sq {v : V} (hv : ‖v‖ = 1) : ‖perp l v‖ ^ 2 = 1 - ⟪l, v⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, perp_inner hl, real_inner_self_eq_norm_sq, hv]; ring

theorem perp_norm {v : V} (hv : ‖v‖ = 1) : ‖perp l v‖ = Real.sqrt (1 - ⟪l, v⟫ ^ 2) := by
  rw [← perp_sq hl hv, Real.sqrt_sq (norm_nonneg _)]

theorem perp_pos {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) : 0 < ‖perp l v‖ := by
  rw [perp_norm hl hv]; exact Real.sqrt_pos.mpr (by linarith)

theorem hat_norm {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) : ‖hat l v‖ = 1 := by
  have p := perp_pos hl hv h
  rw [hat, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne']

theorem hat_inner {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) (k : ⟪l, w⟫ ^ 2 < 1) :
    ⟪hat l v, hat l w⟫ * (Real.sqrt (1 - ⟪l, v⟫ ^ 2) * Real.sqrt (1 - ⟪l, w⟫ ^ 2)) =
      ⟪v, w⟫ - ⟪l, v⟫ * ⟪l, w⟫ := by
  rw [← perp_norm hl hv, ← perp_norm hl hw, ← perp_inner hl]
  simp only [hat, real_inner_smul_left, real_inner_smul_right]
  field_simp [(perp_pos hl hv h).ne', (perp_pos hl hw k).ne']

theorem hat_dependent {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ua : ⟪l, a⟫ ^ 2 < 1) (ub : ⟪l, b⟫ ^ 2 < 1) (uc : ⟪l, c⟫ ^ 2 < 1) {x y z : ℝ}
    (e : l = x • a + y • b + z • c) :
    (x * ‖perp l a‖) • hat l a + (y * ‖perp l b‖) • hat l b + (z * ‖perp l c‖) • hat l c = 0 := by
  have back {v : V} (hv : ‖v‖ = 1) (h : ⟪l, v⟫ ^ 2 < 1) (t : ℝ) :
      (t * ‖perp l v‖) • hat l v = t • perp l v := by
    rw [hat, smul_smul, mul_assoc, mul_inv_cancel₀ (perp_pos hl hv h).ne', mul_one]
  rw [back ha ua, back hb ub, back hc uc]
  have ll : ⟪l, l⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hl]; norm_num
  have s : x * ⟪l, a⟫ + y * ⟪l, b⟫ + z * ⟪l, c⟫ = 1 := by
    have h := congrArg (fun v => ⟪l, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, ll] at h
    linarith
  calc x • perp l a + y • perp l b + z • perp l c
      = (x • a + y • b + z • c) - (x * ⟪l, a⟫ + y * ⟪l, b⟫ + z * ⟪l, c⟫) • l := by
        simp only [perp]; module
    _ = 0 := by rw [s, ← e, one_smul, sub_self]
omit hl

/-- Six incidences: the three normals see the corners under cosines of sum at most 3. -/
theorem six_le {a b c p q r : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {x y z : ℝ}
    (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (e : x • a + y • b + z • c = 0) :
    (⟪p, a⟫ + ⟪p, b⟫) + (⟪q, b⟫ + ⟪q, c⟫) + (⟪r, c⟫ + ⟪r, a⟫) ≤ 3 := by
  have cs {u v w : V} (hu : ‖u‖ = 1) : ⟪u, v⟫ + ⟪u, w⟫ ≤ ‖v + w‖ := by
    rw [← inner_add_right]
    exact (real_inner_le_norm _ _).trans (by rw [hu, one_mul])
  linarith [pair_sums ha hb hc x0 y0 z0 e, cs (v := a) (w := b) hp, cs (v := b) (w := c) hq, cs (v := c) (w := a) hr]

end
end T31.Fan

-- The local theorem audit includes private lemmas.
