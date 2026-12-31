module
public import T31.Ball.Guard

@[expose] public section
namespace T31.Ball
open Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

def upperSq (i j : I) : ℕ :=
  if i=j then 10^22 else ((Orbit.gramInt i j).natAbs + 1)^2

theorem upper_total : (∑ i, ∑ j, upperSq i j) = 3203339547813256613872768 := by
  have a : ((List.finRange 31).map (fun i =>
      ((List.finRange 31).map (upperSq i)).sum)).sum = 3203339547813256613872768 := by
    decide +kernel
  simpa only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using a

theorem sumsq_upper {d : Thomson31.Parameters} (hd : Thomson31.IsReference d) :
    (∑ i, ∑ j, ⟪Thomson31.X d i, Thomson31.X d j⟫^2) ≤ 320333955/1000000 := by
  have h : (10:ℝ)^22 * (∑ i, ∑ j, ⟪Thomson31.X d i, Thomson31.X d j⟫^2) ≤
      ((∑ i, ∑ j, upperSq i j : ℕ) : ℝ) := by
    simp only [Nat.cast_sum,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold upperSq
    split
    · next eq =>
      subst j
      rw [real_inner_self_eq_norm_sq,hd.2.1.1]
      norm_num
    · next ne =>
      let a := (10:ℝ)^11*⟪Thomson31.X d i, Thomson31.X d j⟫
      have ha := Orbit.gram_close hd i j ne
      have e : |a| ≤ |(Orbit.gramInt i j : ℝ)|+1 := by
        have h := abs_sub_abs_le_abs_sub a (Orbit.gramInt i j : ℝ)
        exact sub_le_iff_le_add'.mp (h.trans ha.le)
      have f := pow_le_pow_left₀ (abs_nonneg _) e 2
      rw [sq_abs] at f
      simp only [a,mul_pow,← pow_mul] at f
      simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] using f
  rw [upper_total] at h
  norm_num at h
  linarith only [h]

private theorem vdot (x y : V) : Align.dot x.ofLp y.ofLp = ⟪x,y⟫ := by
  simp [Align.dot,PiLp.inner_apply,mul_comm]

def cov (X : Config 31) (k l : Fin 3) := ∑ i, X i k * X i l

theorem cov_trace (X : Config 31) (hx : ∀ i, ‖X i‖ = 1) :
    ∑ k, cov X k k = 31 := by
  unfold cov
  rw [sum_comm]
  have e (i : I) : (∑ k, X i k * X i k) = 1 := by
    change Align.dot (X i).ofLp (X i).ofLp = _
    rw [vdot,real_inner_self_eq_norm_sq,hx]; norm_num
  simp [e]

theorem cov_sq (X : Config 31) :
    ∑ k, ∑ l, (cov X k l)^2 = ∑ i, ∑ j, ⟪X i,X j⟫^2 := by
  let f := fun i => (X i).ofLp
  simpa only [f,vdot,cov,sq] using (Align.bilin f f f f).symm

theorem cov_dot (X : Config 31) (v : V) :
    ∑ k, ∑ l, cov X k l*(v k*v l) = ∑ i, ⟪X i,v⟫^2 := by
  unfold cov
  simp only [sum_mul]
  conv_lhs => enter [2,k]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← vdot, Align.dot, sq, sum_mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem frame_ineq (X : Config 31) (hx : ∀ i, ‖X i‖ = 1) (v : V) (t b : ℝ) :
    0 ≤ (‖v‖^2)^2 * ((∑ i, ∑ j, ⟪X i,X j⟫^2) + t^2 + 3*b^2 - 2*b*(31+t)) +
      (2*t*‖v‖^2) * (∑ i, ⟪X i,v⟫^2) := by
  let r := ‖v‖^2
  let A (k l : Fin 3) := r*cov X k l + t*(v k*v l)
  have vs : (∑ k, v k*v k) = r := (vdot v v).trans (real_inner_self_eq_norm_sq _)
  have vs2 : (∑ k, ∑ l, (v k*v l)^2) = r^2 := by
    rw [← vs,sq (∑ k, v k*v k),sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  have sqA : (∑ k, ∑ l, (A k l)^2) =
      r^2*(∑ i, ∑ j, ⟪X i,X j⟫^2)+t^2*r^2+(2*t*r)*(∑ i, ⟪X i,v⟫^2) := by
    rw [← cov_sq,← cov_dot,← congrArg (t^2 * ·) vs2]
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by unfold A; ring
  have trA : (∑ k, A k k) = (31+t)*r := by
    simp only [A,sum_add_distrib,← mul_sum,cov_trace X hx,vs]; ring
  have a : ∀ k l, 0 ≤ (A k l)^2 + (if k=l then (b*r)^2 - (2*b*r)*A k k else 0) := by
    intro k l
    split
    · next eq => subst l; nlinarith only [sq_nonneg (A k k-b*r)]
    · simpa using sq_nonneg (A k l)
  have h := sum_nonneg (s:=univ) (fun k _ => sum_nonneg (s:=univ) (fun l _ => a k l))
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_sub_distrib,
    ← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [sqA,trA] at h
  norm_num at h
  unfold r at h
  linarith only [h]

theorem reference_frame {d : Thomson31.Parameters} (hd : Thomson31.IsReference d) :
    FrameLower (Thomson31.X d) (103129/10000) := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have h := frame_ineq _ hd.2.1.1 v (613/20000) (206871/20000)
  have hn : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hv) _
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,mul_le_mul_of_nonneg_left (sumsq_upper hd) (sq_nonneg (‖v‖^2)),sq_nonneg (‖v‖^2)]
end
end T31.Ball
