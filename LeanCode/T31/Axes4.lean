module
public import T31.Regroup4
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
open Real CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def coordMap (a b : V) (r s σ : ℝ) : V →ₗ[ℝ] V where
  toFun p := !₂[(⟪a,p⟫+⟪b,p⟫)/s, (⟪a,p⟫-⟪b,p⟫)/r, 2*σ*sideMap a b p/(r*s)]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [inner_add_right] <;> ring
  map_smul' t p := by
    ext i
    fin_cases i <;> simp [inner_smul_right] <;> ring

theorem general_det (a b p : V) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    sideMap a b p ^ 2 = (1-⟪a,b⟫^2)*‖p‖^2 - ⟪a,p⟫^2 - ⟪b,p⟫^2 +
      2*⟪a,b⟫*⟪a,p⟫*⟪b,p⟫ := by
  have det : PhysicalFace.oriented a b p ^ 2 =
      (⟪a,a⟫*⟪b,b⟫-⟪a,b⟫^2)*⟪p,p⟫ - ⟪b,b⟫*⟪a,p⟫^2 - ⟪a,a⟫*⟪b,p⟫^2 +
      2*⟪a,b⟫*⟪a,p⟫*⟪b,p⟫ := by
    simp only [← T31.Harmonic.dot3_inner,T31.Harmonic.dot3,PhysicalFace.oriented]
    ring
  simp only [real_inner_self_eq_norm_sq,ha,hb,one_pow,mul_one,one_mul] at det
  exact det

theorem coord_sq {r s σ u v w z m : ℝ} (pr : 0 < r) (ps : 0 < s) (sg : σ^2=1)
    (er : r^2=2-2*u) (es : s^2=2+2*u)
    (det : z^2=(1-u^2)*m-v^2-w^2+2*u*v*w) :
    ((v+w)/s)^2 + ((v-w)/r)^2 + (2*σ*z/(r*s))^2 = m := by
  rw [div_pow,div_pow,div_pow,mul_pow,mul_pow,mul_pow,sg,det]
  field_simp
  rw [er,es]
  ring

def coordIso {a b : V} {r s σ : ℝ} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (pr : 0 < r) (ps : 0 < s) (sg : σ^2=1)
    (er : r^2=2-2*⟪a,b⟫) (es : s^2=2+2*⟪a,b⟫) : V →ₗᵢ[ℝ] V where
  toLinearMap := coordMap a b r s σ
  norm_map' p := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← T31.Harmonic.dot3_inner,T31.Harmonic.dot3]
    change _ * _ + _ * _ + _ * _ = _
    rw [← sq,← sq,← sq]
    exact coord_sq pr ps sg er es (general_det a b p ha hb)

def detY (Y : Config) (i j k : Label) :=
  √(Face.Δ (product Y i j) (product Y i k) (product Y j k))

theorem detY_val {Y : Config} (hy : admissible Y) (i j k : Label) :
    detY Y i j k = |sideMap (Y i) (Y j) (Y k)| := by
  unfold detY Face.Δ product
  rw [← Real.sqrt_sq_eq_abs (sideMap _ _ _),general_det _ _ _ (hy.2 _) (hy.2 _),hy.2]
  congr 1
  ring

def coords (Y : Config) (i j k : Label) (s : ℝ) : V :=
  let r := chord Y i j
  let d := √(4-r^2)
  !₂[(product Y i k + product Y j k)/d,(product Y i k - product Y j k)/r,
    2*s*detY Y i j k/(r*d)]

theorem coords_exist {Y : Config} {A : Faceted Y} (hg : Ready31 A) {i j k l : Label} (kl : k≠l)
    (t1 : {i,j,k} ∈ A.tiles) (t2 : {i,j,l} ∈ A.tiles) :
    ∃ F : V ≃ₗᵢ[ℝ] V, F (Y k) = coords Y i j k 1 ∧ F (Y l) = coords Y i j l (-1) := by
  have hy := hg.geo.admiss
  obtain ⟨ij,ik,jk⟩ := tile_ne A t1
  obtain ⟨_,il,jl⟩ := tile_ne A t2
  have sign := A.opposite_sides hy (by norm_num : (0:ℝ)≤0.845) hg.geo.cap t1 t2 ij ik jk il jl kl
  obtain ⟨σ,sg,kp,lp⟩ : ∃ σ : ℝ, σ^2=1 ∧ σ*sideMap (Y i) (Y j) (Y k) = detY Y i j k ∧
      σ*sideMap (Y i) (Y j) (Y l) = -detY Y i j l := by
    rw [detY_val hy,detY_val hy]
    rcases mul_neg_iff.mp sign with ⟨p,q⟩|⟨p,q⟩
    · exact ⟨1,by norm_num,by simp [abs_of_pos p],by simp [abs_of_neg q]⟩
    exact ⟨-1,by norm_num,by simp [abs_of_neg p],by simp [abs_of_pos q]⟩
  have pr : 0 < chord Y i j := norm_sub_pos_iff.mpr (hy.1.ne ij)
  have short := hg.geo.short i j ((A.edge ..).mpr ⟨ij,_,t1,by simp,by simp⟩)
  have h : 0 < 4 - chord Y i j ^ 2 := by nlinarith
  have er := chord_sq hy.2 i j
  have es : (√(4 - chord Y i j ^ 2))^2 = 2+2*⟪Y i,Y j⟫ := by
    rw [Real.sq_sqrt h.le,er]
    ring
  let F := coordIso (hy.2 i) (hy.2 j) pr (Real.sqrt_pos.mpr h) sg er es
  refine ⟨F.toLinearIsometryEquiv rfl,?_,?_⟩
  · change coordMap (Y i) (Y j) _ _ σ (Y k) = _
    simp only [coordMap,coords,LinearMap.coe_mk,AddHom.coe_mk,product,mul_assoc,kp,one_mul]
  change coordMap (Y i) (Y j) _ _ σ (Y l) = _
  simp only [coordMap,coords,LinearMap.coe_mk,AddHom.coe_mk,product,mul_assoc,lp,neg_one_mul]
end
end T31.One
