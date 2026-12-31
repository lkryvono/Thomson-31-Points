module
public import T31.StepsA
public import T31.Support31
public import T31.Geometry31

@[expose] public section
namespace T31.Two
open scoped RealInnerProductSpace
theorem sides_le {n p q r : V} {d : ℝ} (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1)
    (np : ⟪n, p⟫ = d) (nq : ⟪n, q⟫ = d) (nr : ⟪n, r⟫ = d) :
    ‖p - q‖^2 + ‖q - r‖^2 + ‖r - p‖^2 ≤ 9 - 9 * d^2 := by
  have h := sq_nonneg ‖p + q + r - (3 * d) • n‖
  rw [norm_sub_sq_real, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_smul_right, inner_add_left, inner_add_left,
    norm_smul, hn, hp, hq, hr, Real.norm_eq_abs, mul_one, sq_abs, real_inner_comm n p, real_inner_comm n q, real_inner_comm n r,
    np, nq, nr] at h
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, hp, hq, hr, real_inner_comm p r]
  linarith

theorem side16_31 {Y : Config} (hY : minimizes Y) (hu : energy Y ≤ U)
    (n : V) (d : ℝ) (sup : Supports Y n d) (i j k : Label)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ni : ⟪n, Y i⟫ = d) (nj : ⟪n, Y j⟫ = d) (nk : ⟪n, Y k⟫ = d) :
    chord Y i j < 0.850 ∨ chord Y j k < 0.850 ∨ chord Y k i < 0.850 := by
  obtain ⟨hn,top⟩ := sup
  by_contra! no
  obtain ⟨c1,c2,c3⟩ := no
  have hy := hY.1.2
  obtain ⟨l,hl⟩ := support31 hY hu n hn
  have d0 : 0.845 < d := hl.trans_le (top l)
  have d1 : d ≤ 0.87131 := by
    have h := sides_le hn (hy i) (hy j) (hy k) ni nj nk
    rw [chord] at c1 c2 c3
    have := pow_le_pow_left₀ (by norm_num) c1 2
    have := pow_le_pow_left₀ (by norm_num) c2 2
    have := pow_le_pow_left₀ (by norm_num) c3 2
    nlinarith
  set a : Fin 3 → Label := ![i, j, k] with ha
  have inj : Function.Injective a := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  have ht : ∀ x, ⟪n, Y (a x)⟫ = d := fun x => by fin_cases x <;> simp [ha, ni, nj, nk]
  have side : ∀ x, 850/1000 ≤ ‖Y (a x) - Y (a (x+1))‖ := fun x => by
    rw [chord] at c1 c2 c3
    fin_cases x <;> [skip; skip; skip] <;> simp [ha] <;> linarith
  exact planeAExclude hY hu hn top a inj ht side (by linarith) (by linarith)
end T31.Two

-- The local theorem audit includes private lemmas.
