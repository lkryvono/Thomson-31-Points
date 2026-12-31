module
public import T31.DiskCone

@[expose] public section

/-! Scale a ray y to y / M(y), in the plane M=1 of the cycle.
The third point of the edge potential is the barycenter p. -/
namespace T31.Disk
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section

def det (x y z : V) := sideMap x y z

theorem rot (x y z : V) : det y z x = det x y z := side_cyclic x y z
theorem swap (x y z : V) : det y x z = -det x y z := by
  change PhysicalFace.oriented _ _ _ = -PhysicalFace.oriented _ _ _
  unfold PhysicalFace.oriented; ring

theorem affine (M : V →ₗ[ℝ] ℝ) {x y z p : V} (mp : M p = 1) (nz : det x y z ≠ 0) :
    M x * det y z p + M y * det z x p + M z * det x y p = det x y z := by
  have h := congrArg M (basis_expand x y z p nz)
  simp only [map_add,map_smul,smul_eq_mul,mp] at h
  change 1 = det p y z / det x y z * M x + det x p z / det x y z * M y +
    det x y p / det x y z * M z at h
  rw [← rot p y z,rot z x p] at h
  field_simp at h
  linarith only [h]

variable {Y : Config} (A : Faceted Y) {i j k v : Label}

structure Plane (Y : Config) (B : Finset Label) where
  M : V →ₗ[ℝ] ℝ
  p : V
  mp : M p = 1
  onB : ∀ i ∈ B, M (Y i) = 1
  small : ∀ x ∈ B, ∀ y ∈ B, |det (Y x) (Y y) p| ≤ 0.781/3

theorem exists_plane (hy : admissible Y) (cap : Cap Y 0.845) (cy : triangle A.mask i j k) :
    Nonempty (Plane Y {i,j,k}) := by
  let d := sideMap (Y i) (Y j) (Y k)
  have dn : d ≠ 0 := A.clique_side_nonzero hy cap cy
  let M := d⁻¹ • (sideMap (Y j) (Y k) + sideMap (Y k) (Y i) + sideMap (Y i) (Y j))
  have mi : M (Y i) = 1 := by
    simp only [M,LinearMap.smul_apply,LinearMap.add_apply,side_first,side_second,
      side_cyclic (Y i) (Y j) (Y k),add_zero,smul_eq_mul]
    exact inv_mul_cancel₀ dn
  have mj : M (Y j) = 1 := by
    simp only [M,LinearMap.smul_apply,LinearMap.add_apply,side_first,side_second,
      side_cyclic (Y j) (Y k) (Y i),side_cyclic (Y i) (Y j) (Y k),zero_add,add_zero,smul_eq_mul]
    exact inv_mul_cancel₀ dn
  have mk : M (Y k) = 1 := by
    simp only [M,LinearMap.smul_apply,LinearMap.add_apply,side_first,side_second,zero_add,smul_eq_mul]
    exact inv_mul_cancel₀ dn
  let p := (1/3 : ℝ) • (Y i + Y j + Y k)
  refine ⟨M,p,by simp [p,mi,mj,mk];norm_num,?_,?_⟩
  · intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> assumption
  · have u := det_lt A hy cap cy
    have same (a : Label) : |det (Y a) (Y a) p| ≤ 0.781/3 := by
      have t := swap (Y a) (Y a) p
      rw [show det (Y a) (Y a) p = 0 by linarith,abs_zero];norm_num
    have ab : |det (Y i) (Y j) p| ≤ 0.781/3 := by
      simp only [p,det,map_smul,map_add,side_first,side_second,zero_add,smul_eq_mul,abs_mul]
      norm_num;linarith
    have bc : |det (Y j) (Y k) p| ≤ 0.781/3 := by
      simp only [p,det,map_smul,map_add,side_first,side_second,add_zero,smul_eq_mul,abs_mul,
        side_cyclic (Y i) (Y j) (Y k)]
      norm_num;linarith
    have ca : |det (Y k) (Y i) p| ≤ 0.781/3 := by
      simp only [p,det,map_smul,map_add,side_first,side_second,add_zero,zero_add,smul_eq_mul,abs_mul,
        side_cyclic (Y j) (Y k) (Y i),side_cyclic (Y i) (Y j) (Y k)]
      norm_num;linarith
    intro x hx y hyy
    simp only [mem_insert,mem_singleton] at hx hyy
    rcases hx with rfl|rfl|rfl <;> rcases hyy with rfl|rfl|rfl <;>
      first | exact same _ | assumption | (rw [swap,abs_neg];assumption)

def Plane.wt {B : Finset Label} (P : Plane Y B) (v : Label) := (P.M (Y v))⁻¹

theorem weight (hy : admissible Y) (cap : Cap Y 0.845) (cy : triangle A.mask i j k)
    (P : Plane Y {i,j,k}) (inside : Inside Y i j k v) : 0.786 ≤ P.wt v := by
  obtain ⟨_,a,b,c,ha,hb,hc,e⟩ := inside
  have h := congrArg (fun x : V => ⟪x,x⟫) e
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,sq_abs,hy.2,one_pow,mul_one,real_inner_comm (Y i) (Y j),
    real_inner_comm (Y j) (Y k),real_inner_comm (Y k) (Y i)] at h
  have ab := mul_le_mul_of_nonneg_left (dot_le A hy cap cy.2.2.2.1) (mul_pos ha hb).le
  have bc := mul_le_mul_of_nonneg_left (dot_le A hy cap cy.2.2.2.2.1) (mul_pos hb hc).le
  have ca := mul_le_mul_of_nonneg_left (dot_le A hy cap cy.2.2.2.2.2) (mul_pos hc ha).le
  have q : 0.618*(a+b+c)^2 ≤ 1 := by
    nlinarith only [h,ab,bc,ca,sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a),
      sq_nonneg (a+b+c)]
  unfold Plane.wt
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,P.onB i (by simp),P.onB j (by simp),P.onB k (by simp)]
  simp only [smul_eq_mul,mul_one]
  rw [← one_div,le_div_iff₀ (by positivity)]
  nlinarith only [q,sq_nonneg (a+b+c-1.272)]

end
end T31.Disk

-- The local theorem audit includes private lemmas.
