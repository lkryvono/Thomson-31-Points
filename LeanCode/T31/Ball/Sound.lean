module
public import T31.Ball.Duel

@[expose] public section

/-! P24. A stationary comparison from a polynomial certificate. -/
namespace T31.Ball
open Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
variable {n : ℕ} {X Y d : Config n} {b : Data n}

theorem coord_sq (d : Config n) (p : Coord n) : d p.1 p.2 ^ 2 ≤ mass d := by
  apply le_trans _ (single_le_sum (f := fun i => ‖d i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p.1))
  have eq : ‖d p.1‖^2 = ∑ k, d p.1 k ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [Real.inner_apply,sq]
  rw [eq]
  exact single_le_sum (f := fun k => d p.1 k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ p.2)

theorem residue_bound (le : mass d ≤ 1) (r : Residue n) :
    |r.eval d| ≤ |r.coeff| * mass d := by
  have prod (l : List (Coord n)) : |(l.map fun p => d p.1 p.2).prod| ≤ 1 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, abs_mul]
      have h := coord_sq d a
      have ha : |d a.1 a.2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      exact (mul_le_mul ha ih (abs_nonneg _) zero_le_one).trans (by norm_num)
  have pair : |d r.i.1 r.i.2 * d r.j.1 r.j.2| ≤ mass d := by
    have h := coord_sq d r.i
    have k := coord_sq d r.j
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (d r.i.1 r.i.2 + d r.j.1 r.j.2)],
      by nlinarith [sq_nonneg (d r.i.1 r.i.2 - d r.j.1 r.j.2)]⟩
  rw [Residue.eval,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul pair (prod r.extra) (abs_nonneg _)
      ((abs_nonneg _).trans pair)).trans (mul_one _).le) (abs_nonneg _)

theorem residual_lower (le : mass d ≤ 1) (rs : List (Residue n)) :
    -(rs.map fun r => |r.coeff|).sum * mass d ≤ (rs.map (Residue.eval d)).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := (abs_le.mp (residue_bound le r)).1
    linarith

theorem block_nonneg (hr : mass d ≤ b.R2)
    (hi : ∀ i j, i < j → ‖X i - X j + (d i - d j)‖ ≤ b.hi i j) (bs : List (Block n)) :
    0 ≤ (bs.map fun a => Factor.atD b X d a.scale * form a.K (a.f d)).sum := by
  have fac : ∀ a, 0 ≤ Factor.atD b X d a := by
    intro a
    cases a with
    | plain => exact zero_le_one
    | radial => exact sub_nonneg.mpr hr
    | edge i j lt => exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hi i j lt) 2)
  induction bs with
  | nil => simp
  | cons a bs ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg (fac _) (a.psd _)) ih

theorem Certificate.positive (c : Certificate X b) : PosOK X b.w b.R2 b.hi := by
  intro d hd hg hp hr hi
  rw [c.identity d hd hg]
  have low := residual_lower (hr.trans c.radius.2.1) c.residual
  have nn := block_nonneg hr hi c.blocks
  have h : 0 ≤ (c.residual.map fun r => |r.coeff|).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _
  have s := mul_lt_mul_of_pos_right c.margin hp
  have a := (mul_le_mul_of_nonneg_left (c.lift d) (h.trans c.margin.le)).trans (c.psd _)
  linarith only [low,nn,s,a]

theorem mass_bound (c : Certificate X b) {g t : ℝ} (hg : g ≤ b.T)
    (h1 : t^2/12 ≤ g) (h2 : b.α*t - 5*t^2/12 ≤ g) : t ≤ b.R2 := by
  have h := c.radius.1
  have k := c.radius.2.2
  have ht : t < b.α := by
    by_contra! e
    have m := pow_le_pow_left₀ (h.trans k.le) e 2
    linarith only [m,c.small,hg,h1]
  by_contra! e
  have pos : 0 < 12*b.α-5*(t+b.R2) := by linarith
  linarith only [h2,hg,c.limit,mul_pos (sub_pos.mpr e) pos]

theorem ball_sound (hx : admissible X) (sx : stationary X) (hy : admissible Y) (sy : stationary Y)
    (le : energy Y ≤ energy X) (c : Certificate X b) (w : InWindows b Y) (hg : gram X Y ≤ b.T) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Q ∘ Y = X := by
  obtain ⟨Q,g,h1,h2⟩ := gram_aligned hx.2 c.frame hy.2
  have hr := mass_bound c hg h1 h2
  have nn : 0 ≤ mass (Q ∘ Y - X) := sum_nonneg fun _ _ => sq_nonneg _
  rcases nn.eq_or_lt with h | hp
  · refine ⟨Q, funext fun i => ?_⟩
    have e := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h.symm i (mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (two_ne_zero)).mp e))
  have ha : admissible (Q ∘ Y) :=
    ⟨Q.injective.comp hy.1,fun i => by rw [Function.comp_apply,Q.norm_map,hy.2]⟩
  have bad := duel hx ha sx (stationary_map sy Q) g c.slope hr hp b.w (lo := b.lo) (hi := b.hi)
    (fun i j h => by rw [chord_map]; exact ⟨(w i j h).1,(w i j h).2,c.slots i j h⟩) c.positive
  exact False.elim (bad.not_ge ((energy_map Y Q).le.trans le))

theorem exterior : Exterior := by
  intro n X Y b hx sx hy sy le c w neq
  exact lt_of_not_ge fun hg => neq (ball_sound hx sx hy sy le c w hg)
end
end T31.Ball
