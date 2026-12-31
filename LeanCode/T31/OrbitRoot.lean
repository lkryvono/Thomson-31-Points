module
public import T31.OrbitLip
public import T31.OrbitSymmetry
public import T31.Conclusion

@[expose] public section

/-! Recover the exact stationary point. The Jacobian estimate proves that the
rounded preconditioner is injective, so the fixed point solves the force equations. -/
namespace T31.Orbit
open Finset Thomson31
noncomputable section
set_option maxHeartbeats 600000

def lin (M : A → A → ℝ) : Parameters →ₗ[ℝ] Parameters where
  toFun := product M
  map_add' v w := by
    funext a
    simp [product,mul_add,sum_add_distrib]
  map_smul' c v := by
    funext a
    simp [product,mul_sum,mul_left_comm]

theorem defect_apply (d v : Parameters) :
    product (DT d) v = v - product B (product (R.J d) v) := by
  funext a
  change (∑ b, ((if a=b then (1:ℝ) else 0) - ∑ k, B a k * R.J d k b) * v b) =
    v a - ∑ k, B a k * ∑ b, R.J d k b * v b
  simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
    sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f := fun b k => B a k * (R.J d k b * v b))]

theorem defect_norm (v : Parameters) : ‖product (DT center) v‖ ≤ 1/2 * ‖v‖ := by
  have hc : Near bigR center := fun i => by simp [bigR]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/2 * ‖v‖)).mpr
  intro i
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |DT center i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, L i j * ‖v‖ := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (DT_bound hc i j) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v j)
        (abs_nonneg _) (L_nonneg i j)
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right (slope_bound i) (norm_nonneg _)

theorem B_injective : Function.Injective (lin B) := by
  let C := (lin B).comp (lin (R.J center))
  have ker (v : Parameters) (hv : C v = 0) : v = 0 := by
    have h := defect_norm v
    change product B (product (R.J center) v) = 0 at hv
    rw [defect_apply,hv,sub_zero] at h
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  have inj : Function.Injective C := by
    intro x y he
    exact sub_eq_zero.mp (ker _ (by rw [map_sub,he,sub_self]))
  have sur := LinearMap.injective_iff_surjective.mp inj
  apply LinearMap.injective_iff_surjective.mpr
  intro y
  obtain ⟨v,hv⟩ := sur y
  exact ⟨lin (R.J center) v,hv⟩

theorem fixed_iff (d : Parameters) : T d = d ↔ R.F d = 0 := by
  change d - lin B (R.F d) = d ↔ _
  rw [sub_eq_self]
  exact ⟨fun h => B_injective (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

theorem root_fixed {d : Parameters} (hd : IsReference d) : T d = d :=
  (fixed_iff d).mpr ((R.complete hd.2.1).mp hd.2.2)

theorem root_small : ∃ d, IsReference d ∧ Near smallR d := by
  obtain ⟨d,hd,hf⟩ := exists_small_fixed
  have hy := regular (fit_large (near_mono hd radii.2))
  exact ⟨d,⟨box_of_small hd,hy,(R.complete hy).mpr ((fixed_iff d).mp hf)⟩,hd⟩

theorem unique {d e : Parameters} (hd : IsReference d) (he : IsReference e) : d = e :=
  fixed_unique (near_of_box hd.1) (near_of_box he.1) (root_fixed hd) (root_fixed he)

theorem exists_unique_reference : ∃! d : Parameters, IsReference d := by
  obtain ⟨d,hd,_⟩ := root_small
  exact ⟨d,hd,fun _ he => unique he hd⟩

theorem reference_near {d : Parameters} (hd : IsReference d) : Near smallR d := by
  obtain ⟨e,he,h⟩ := root_small
  rwa [unique hd he]

/-- With P1 proved, only classification remains. -/
theorem _root_.T31.thomson_31_of_classification
    (classify : ∀ d, IsReference d → ∀ Y, minimizes Y → stationary Y → T31.Congruent Y (X d)) :
    Statement :=
  thomson_31_points ⟨exists_unique_reference,classify⟩

end
end T31.Orbit

-- The local theorem audit includes private lemmas.
