module
public import T31.StepsL
public import T31.Support31
public import T31.Geometry31

@[expose] public section
namespace T31.Two
open scoped RealInnerProductSpace
theorem longest31 {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U)
    (n : V) (d : ℝ) (sup : Supports Y n d) (i j : Label)
    (ni : ⟪n,Y i⟫ = d) (nj : ⟪n,Y j⟫ = d) : chord Y i j < 1.0623 := by
  obtain ⟨hn,top⟩ := sup
  obtain ⟨l,hl⟩ := support31 hy hu n hn
  have d0 : 0.845 < d := hl.trans_le (top l)
  by_contra! h
  rw [chord] at h
  have ij : i ≠ j := by rintro rfl; norm_num at h
  have d1 : d ≤ 0.8473 := by
    have q := sq_nonneg ‖Y i + Y j - (2*d) • n‖
    rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, inner_add_left,
      norm_smul, hn, hy.1.2, hy.1.2, Real.norm_eq_abs, mul_one, sq_abs,
      real_inner_comm n (Y i), real_inner_comm n (Y j), ni, nj] at q
    have r := pow_le_pow_left₀ (by norm_num) h 2
    rw [norm_sub_sq_real, hy.1.2, hy.1.2] at r
    nlinarith
  let a : Fin 2 → Label := ![i,j]
  have inj : Function.Injective a := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [a,ij,ij.symm]
  have onA : ∀ j, ⟪n,Y (a j)⟫ = d := by
    intro x
    fin_cases x <;> simp [a,ni,nj]
  have side : ∀ j, 10623/10000 ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    intro x
    fin_cases x
    · change 10623/10000 ≤ ‖Y i - Y j‖; linarith
    · change 10623/10000 ≤ ‖Y j - Y i‖; rw [norm_sub_rev]; linarith
  exact planeLExclude hy hu hn top a inj onA side (by linarith) (by linarith)
end T31.Two

-- The local theorem audit includes private lemmas.
