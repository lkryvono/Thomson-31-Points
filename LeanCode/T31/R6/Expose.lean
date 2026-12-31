module
public import T31.R6.Cap

@[expose] public section
namespace T31.Neighbor
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {Y : Config} {A : Faceted Y} {i j k : Label} {f : Chart}

theorem tilt (p b c : Label → ℝ) (u : ℝ) :
    ∃ r : ℝ, ∀ l, p l < 0 → r*p l+u*b l+c l < u := by
  let v (l : Label) := (u*b l+c l-u)/(-p l)
  obtain ⟨a,_,ha⟩ := univ.exists_max_image v univ_nonempty
  refine ⟨v a+1,fun l hl => ?_⟩
  have t : v l < v a+1 := by linarith [ha l (mem_univ _)]
  have g := (div_lt_iff₀ (neg_pos.mpr hl)).mp t
  linarith

theorem expose (h : Position A i j f) (cap : Cap Y 0.845) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (pk : 0 ≤ f.p (Y k)) (bk : f.b (Y k) < 0) (ck : 0 ≤ f.c (Y k))
    (top : ∀ l, i ≠ l → j ≠ l → f.p (Y l) ≤ f.p (Y k)) : A.Edge j k := by
  have a := h.inside ik jk pk
  have cp : 0 < f.c (Y k) := by
    have e := a.cl
    rw [abs_of_nonneg ck] at e
    unfold J at e
    linarith [a.pu,a.xu]
  have claim : ∃ r u : ℝ, 0 < u ∧ r*f.p (Y k)+u*f.b (Y k)+f.c (Y k) = u ∧
      ∀ l, i ≠ l → j ≠ l → k ≠ l → r*f.p (Y l)+u*f.b (Y l)+f.c (Y l) < u := by
    rcases pk.eq_or_lt with e|e
    · let u := f.c (Y k)/(1-f.b (Y k))
      have d : 0 < 1-f.b (Y k) := by linarith
      have u0 : 0 < u := div_pos cp d
      obtain ⟨r,H⟩ := tilt (fun l => f.p (Y l)) (fun l => f.b (Y l)) (fun l => f.c (Y l)) u
      refine ⟨r,u,u0,?_,?_⟩
      · rw [← e,mul_zero,zero_add]
        have e1 : u*(1-f.b (Y k)) = f.c (Y k) := div_mul_cancel₀ _ d.ne'
        linarith
      intro l il jl kl
      rcases lt_or_ge (f.p (Y l)) 0 with g|g
      · exact H l g
      have z := (h.other ij ik jk il jl kl a bk cp g).1
      rw [show f.p (Y l) = 0 by linarith [top l il jl],mul_zero]
      have m : f.b (Y l) < 1 := by linarith [le_abs_self (f.b (Y l)),h.bound il jl]
      linarith [mul_lt_mul_of_pos_left m u0]
    · let r := (K-K*f.b (Y k)-f.c (Y k))/f.p (Y k)
      have er : r*f.p (Y k)+K*f.b (Y k)+f.c (Y k) = K := by
        unfold r; rw [div_mul_cancel₀ _ e.ne'];ring
      have rr : 4 < r := by
        apply (lt_div_iff₀ e).mpr
        have m := a.cu
        rw [abs_of_nonneg ck] at m
        unfold K
        linarith [a.pu]
      refine ⟨r,K,by norm_num [K],er,?_⟩
      intro l il jl kl
      rcases lt_or_ge (f.p (Y l)) 0 with g|g
      · have out := outside g (show f.b (Y l)+f.p (Y l) ≤ 0.51044 by
          linarith [le_abs_self (f.b (Y l)),h.bound il jl]) f.ratio.1 (f.circle (h.hy.1.2 l))
        linarith only [out,mul_lt_mul_of_neg_right rr g]
      have z := (h.other ij ik jk il jl kl a bk cp g).2
      linarith only [z,er,mul_le_mul_of_nonneg_left (top l il jl) (show 0 ≤ r by linarith)]
  obtain ⟨r,u,hu,z,strict⟩ := claim
  let v := r • f.m + u • f.n + f.u
  have eq (w : V) : ⟪v,w⟫ = r*f.p w+u*f.b w+f.c w+r*((1-f.d)/f.d) := by
    simp only [v,inner_add_left,real_inner_smul_left,Chart.p,Chart.b,Chart.c]
    ring
  apply Two.edge_of_exposed h.hy.1 A (by norm_num : (0:ℝ) ≤ 0.845) cap jk
    (m:=v) (d:=u+r*((1-f.d)/f.d))
  · rw [eq,h.pj0,h.bj,h.cj]; ring
  · rw [eq,z]
  intro l lj lk
  rw [eq]
  by_cases il : i = l
  · subst l; rw [h.pi0,h.bi,h.ci]; linarith
  exact add_lt_add_left (strict _ il lj.symm lk.symm) _

end
end T31.Neighbor
