module
public import T31.FaceAngle
public import T31.JumpRamp

@[expose] public section

namespace T31.Jump
open Set Finset
noncomputable section
set_option maxHeartbeats 800000

/-- Derivatives on the smooth pieces. The functions d and e may take
arbitrary values at the knots. No endpoint derivatives are required. -/
structure Piecewise (u : ℝ → ℝ) (s : Finset ℝ) (a : ℝ) (J : ℝ → ℝ) : Prop where
  cont : ContinuousOn u (Icc 0 1)
  knots : ∀ b ∈ s, b ∈ Ioo (0:ℝ) 1
  nonneg : ∀ b ∈ s, 0 ≤ J b
  smooth : ∃ d e : ℝ → ℝ, ∀ x ∈ Ioo (0:ℝ) 1, x ∉ s →
    HasDerivAt u (d x) x ∧ HasDerivAt d (e x) x ∧ -2*a ≤ e x
  jumps : ∀ b ∈ s, ∃ l r, HasDerivWithinAt u l (Iio b) b ∧
    HasDerivWithinAt u r (Ioi b) b ∧ l ≤ r + J b

variable {u : ℝ → ℝ} {a : ℝ} {J : ℝ → ℝ} {s : Finset ℝ}

def bend (u : ℝ → ℝ) (a x : ℝ) := u x + a*x^2

theorem bend_deriv (a x : ℝ) : HasDerivAt (fun z : ℝ => a*z^2) (2*a*x) x :=
  ((Face.deriv_sq x).const_mul a).congr_deriv (by ring)

theorem Piecewise.spans (h : Piecewise u s a J) : Spans s (bend u a + raises s J) := by
  intro b c lo hi lt clear
  obtain ⟨d,e,ok⟩ := h.smooth
  have good (x) (hx : x ∈ interior (Icc b c)) :
      HasDerivAt u (d x) x ∧ HasDerivAt d (e x) x ∧ -2*a ≤ e x := by
    rw [interior_Icc] at hx
    exact ok _ ⟨lo.trans_lt hx.1,hx.2.trans_le hi⟩ (fun m => clear x m hx)
  have f : ConvexOn ℝ (Icc b c) (bend u a) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => d x + 2*a*x)
      (f'' := fun x => e x + 2*a) (convex_Icc b c) ?_ ?_ ?_ ?_
    · exact (h.cont.mono (Icc_subset_Icc lo hi)).add (fun x _ => (bend_deriv a x).continuousAt.continuousWithinAt)
    · intro x hx
      exact ((good x hx).1.add (bend_deriv a x)).hasDerivWithinAt
    · intro x hx
      have g : HasDerivAt (fun z : ℝ => 2*a*z) (2*a) x := by
        simpa using ((hasDerivAt_id x).const_mul (2*a))
      exact ((good x hx).2.1.add g).hasDerivWithinAt
    · intro x hx; linarith [(good x hx).2.2]
  exact f.add (raises_convex h.nonneg b c)

theorem Piecewise.corrected (h : Piecewise u s a J) :
    ConvexOn ℝ (Icc 0 1) (bend u a + raises s J) := by
  apply global h.spans
  intro x hx
  have corrected : ∃ l r, HasDerivWithinAt u l (Iio x) x ∧ HasDerivWithinAt u r (Ioi x) x ∧
      l ≤ r + if x ∈ s then J x else 0 := by
    by_cases m : x ∈ s
    · rw [if_pos m]; exact h.jumps x m
    · obtain ⟨d,e,ok⟩ := h.smooth
      have t := (ok x hx m).1
      exact ⟨d x,d x,t.hasDerivWithinAt,t.hasDerivWithinAt,by simp [m]⟩
  obtain ⟨l,r,dl,dr,bd⟩ := corrected
  exact raised_join (f := bend u a) (dl.add (bend_deriv a x).hasDerivWithinAt)
    (dr.add (bend_deriv a x).hasDerivWithinAt) (by linarith)

theorem Piecewise.bound (h : Piecewise u s a J) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    u t ≤ (1-t)*u 0+t*u 1+a*t*(1-t) + ∑ b ∈ s, J b*b*(1-b) := by
  have ep : (0:ℝ) ≤ 1 := zero_le_one
  have v := h.corrected.2 (left_mem_Icc.mpr ep) (right_mem_Icc.mpr ep) (sub_nonneg.mpr t1) t0
      (by ring)
  have z : raises s J 0 = 0 := by
    apply sum_eq_zero
    intro b hb
    simp [ramp,(h.knots b hb).1.le]
  simp only [smul_eq_mul,Pi.add_apply,mul_zero,mul_one,zero_add,z,add_zero,bend] at v
  have cost : t * raises s J 1 - raises s J t ≤ ∑ b ∈ s, J b*b*(1-b) := by
    unfold raises
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro b hb
    have d := h.knots b hb
    have p := h.nonneg b hb
    unfold ramp
    rw [max_eq_right (sub_nonneg.mpr d.2.le)]
    rcases le_total t b with e|e
    · rw [max_eq_left (sub_nonpos.mpr e)]
      nlinarith only [mul_le_mul_of_nonneg_right e (mul_nonneg p (sub_nonneg.mpr d.2.le))]
    · rw [max_eq_right (sub_nonneg.mpr e)]
      nlinarith only [mul_le_mul_of_nonneg_right e (mul_nonneg p d.1.le)]
  linarith only [v,cost]
end
end T31.Jump

-- The local theorem audit includes private lemmas.
