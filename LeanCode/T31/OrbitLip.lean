module
public import T31.OrbitBox

@[expose] public section
/-! Summing along coordinate segments gives the sup norm contraction.
Only the entrywise uniform bounds L are used for this argument. -/
namespace T31.Orbit
open Finset Thomson31
noncomputable section
set_option maxHeartbeats 600000

theorem scalar_lip (d : Parameters) (hd : Near bigR d) (a b : A) (s t : ℝ)
    (hs : |s - center b| ≤ bigR) (ht : |t - center b| ≤ bigR) :
    |T (R.line d b t) a - T (R.line d b s) a| ≤ L a b * |t-s| := by
  have ord (u v : ℝ) (hu : |u - center b| ≤ bigR) (hv : |v - center b| ≤ bigR)
      (uv : u ≤ v) :
      |T (R.line d b v) a - T (R.line d b u) a| ≤ L a b * |v-u| := by
    have mem (r) (hr : r ∈ Set.Icc u v) : Near bigR (R.line d b r) := by
      intro k
      by_cases h : k=b
      · rw [R.line,h,Function.update_self]
        obtain ⟨hl,hh⟩ := hr
        rw [abs_le] at hu hv ⊢
        constructor <;> linarith
      · rw [R.line,Function.update_of_ne h]
        exact hd k
    have e := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := u) (b := v) (f := fun t => T (R.line d b t) a)
      (f' := fun t => DT (R.line d b t) a b) (C:=L a b)
      (fun r hr => (deriv_T d a b (mem r hr)).hasDerivWithinAt)
      (fun r hr => by rw [Real.norm_eq_abs]; exact DT_bound (mem r (Set.Ico_subset_Icc_self hr)) _ _)
      v ⟨uv,le_rfl⟩
    rwa [Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr uv)] at e
  rcases le_total s t with e|e
  · exact ord s t hs ht e
  · rw [abs_sub_comm,abs_sub_comm t s]
    exact ord t s ht hs e

theorem L_nonneg (a b : A) : 0 ≤ L a b := by unfold L; positivity

theorem contraction {d e : Parameters} (hd : Near bigR d) (he : Near bigR e) :
    ‖T d - T e‖ ≤ 1/2 * ‖d-e‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/2 * ‖d-e‖)).mpr
  intro a
  let mix := fun s : Finset A => fun i => if i ∈ s then d i else e i
  have hm (s : Finset A) : Near bigR (mix s) := by
    intro k
    unfold mix
    split
    · exact hd k
    · exact he k
  have go (s : Finset A) : |T (mix s) a - T e a| ≤ (∑ b ∈ s, L a b) * ‖d-e‖ := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert b s bs ih =>
      have x : R.line (mix s) b (e b) = mix s := by
        funext k
        by_cases h : k=b
        · simp [R.line,h,mix,bs]
        · simp [R.line,h]
      have y : R.line (mix s) b (d b) = mix (insert b s) := by
        funext k
        by_cases h : k=b
        · simp [R.line,h,mix]
        · simp [R.line,h,mix]
      have one := scalar_lip _ (hm s) a b _ _ (he b) (hd b)
      rw [x,y] at one
      have bd : |d b - e b| ≤ ‖d-e‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (d-e) b
      rw [sum_insert bs,add_mul]
      exact (abs_sub_le _ (T (mix s) a) _).trans
        (add_le_add (one.trans (mul_le_mul_of_nonneg_left bd (L_nonneg a b))) ih)
  have last := (go univ).trans (mul_le_mul_of_nonneg_right (slope_bound a) (norm_nonneg _))
  simpa [mix,Real.norm_eq_abs] using last

theorem start_norm : ‖T center - center‖ ≤ 1 / 10^40 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1 / 10^40)).mpr
  intro a
  simpa only [T,Pi.sub_apply,Real.norm_eq_abs,sub_right_comm,sub_self,zero_sub,abs_neg]
    using initial a

open scoped NNReal in
theorem exists_small_fixed : ∃ d, Near smallR d ∧ T d = d := by
  let S := Metric.closedBall center smallR
  have mem (d : Parameters) : d ∈ S ↔ Near smallR d := by
    rw [near_norm radii.1.le,← dist_eq_norm]
    exact Metric.mem_closedBall
  have c : center ∈ S := Metric.mem_closedBall_self radii.1.le
  have big {d : Parameters} (h : d ∈ S) := near_mono ((mem d).mp h) radii.2
  have maps : Set.MapsTo T S S := by
    intro d hd
    rw [mem,near_norm radii.1.le]
    have h := (near_norm radii.1.le d).mp ((mem d).mp hd)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (T center) _).trans
    apply (add_le_add (contraction (big hd) (big c)) start_norm).trans
    unfold smallR at *
    linarith
  have cont : ContractingWith (1/2 : ℝ≥0) (maps.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T x.val) (T y.val) ≤ _ * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    simpa using contraction (big x.2) (big y.2)
  obtain ⟨d,hd,f,_,_⟩ := cont.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps c
    (edist_ne_top _ _)
  exact ⟨d,(mem d).mp hd,f⟩

theorem fixed_unique {d e : Parameters} (hd : Near bigR d) (he : Near bigR e)
    (fd : T d = d) (fe : T e = e) : d = e := by
  have h := contraction hd he
  rw [fd,fe] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (d-e)]))

end
end T31.Orbit

-- The local theorem audit includes private lemmas.
