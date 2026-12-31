module
public import T31.R6.Dis

@[expose] public section
namespace T31.Neighbor
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000

def detv (a b : V) : V := !₂[a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]
theorem det_prod (a b x y : V) :
    ⟪detv a b,x⟫ * ⟪detv a b,y⟫ =
      (⟪a,a⟫*⟪b,b⟫-⟪a,b⟫^2)*⟪x,y⟫ - ⟪b,b⟫*⟪a,x⟫*⟪a,y⟫ - ⟪a,a⟫*⟪b,x⟫*⟪b,y⟫
      + ⟪a,b⟫*(⟪a,x⟫*⟪b,y⟫+⟪a,y⟫*⟪b,x⟫) := by
  simp only [PiLp.inner_apply,Fin.sum_univ_three]
  simp [detv]
  ring

structure Chart where
  m : V
  n : V
  u : V
  d : ℝ
  pos : 0 < d
  hi : d ≤ 0.5245^2
  prod : ∀ x y : V, ⟪x,y⟫ =
    (1-d)+d*((⟪m,x⟫-(1-d)/d)+(⟪m,y⟫-(1-d)/d)+
      d/(1-d)*(⟪m,x⟫-(1-d)/d)*(⟪m,y⟫-(1-d)/d)+⟪n,x⟫*⟪n,y⟫+⟪u,x⟫*⟪u,y⟫)

namespace Chart
variable (f : Chart)
def p (x : V) := ⟪f.m,x⟫-(1-f.d)/f.d
def b (x : V) := ⟪f.n,x⟫
def c (x : V) := ⟪f.u,x⟫
def r := f.d/(1-f.d)
theorem ratio : 0 ≤ f.r ∧ f.r ≤ 0.39 := by
  have a : 0 < 1-f.d := by linarith [f.hi]
  exact ⟨div_nonneg f.pos.le a.le,(div_le_iff₀ a).mpr (by linarith [f.hi])⟩
theorem dot (x y : V) : ⟪x,y⟫ =
    (1-f.d)+f.d*(f.p x+f.p y+f.r*f.p x*f.p y+f.b x*f.b y+f.c x*f.c y) := f.prod x y
theorem circle {x : V} (hx : ‖x‖ = 1) :
    f.b x^2 + f.c x^2 = 1 - 2*f.p x - f.r*(f.p x)^2 := by
  have E := f.dot x x
  rw [real_inner_self_eq_norm_sq,hx] at E
  apply mul_left_cancel₀ f.pos.ne'
  linarith only [E]
end Chart

theorem make_chart (X Y Z : V) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1)
    (dx : 0 < ‖X-Y‖) (h : ‖X-Y‖ ≤ 1.049) :
    ∃ f : Chart, f.p X = 0 ∧ f.p Y = 0 ∧ f.b X = -1 ∧ f.b Y = 1 ∧
      f.c X = 0 ∧ f.c Y = 0 ∧ 0 ≤ f.c Z ∧
      ∀ w, (⟪X+Y,w⟫ - ⟪X+Y,X⟫) = 2*f.d*f.p w := by
  let d := ‖X-Y‖^2/4
  let m := (2:ℝ)⁻¹ • (X+Y)
  let n := (2:ℝ)⁻¹ • (Y-X)
  have dp : 0 < d := by unfold d; positivity
  have up : d ≤ 0.5245^2 := by unfold d; nlinarith
  have hp : 0 < 1-d := by linarith
  have xx : ⟪X,X⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hx]; norm_num
  have yy : ⟪Y,Y⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hy]; norm_num
  have xy : ⟪X,Y⟫ = 1-2*d := by unfold d; rw [norm_sub_sq_real,hx,hy]; ring
  have yx := (real_inner_comm X Y).trans xy
  have mm : ⟪m,m⟫ = 1-d := by
    simp only [m,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,xx,yy,xy,yx]; ring
  have nn : ⟪n,n⟫ = d := by
    simp only [n,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,xx,yy,xy,yx]; ring
  have mn : ⟪m,n⟫ = 0 := by
    simp only [m,n,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_sub_right,xx,yy,xy,yx]; ring
  obtain ⟨u,uz,det⟩ : ∃ u : V, 0 ≤ ⟪u,Z⟫ ∧ ∀ x y,
      ⟪u,x⟫ * ⟪u,y⟫ = ⟪detv m n,x⟫ * ⟪detv m n,y⟫ := by
    rcases le_total 0 ⟪detv m n,Z⟫ with e|e
    · exact ⟨_,e,fun _ _ => rfl⟩
    · exact ⟨-detv m n, by rw [inner_neg_left];exact neg_nonneg.mpr e,
        fun _ _ => by rw [inner_neg_left,inner_neg_left,neg_mul_neg]⟩
  let f : Chart := ⟨d⁻¹ • m,d⁻¹ • n,(d*Real.sqrt (1-d))⁻¹ • u,d,dp,up,by
    intro x y
    simp only [real_inner_smul_left]
    have e := (det x y).trans (det_prod m n x y)
    rw [mm,nn,mn] at e
    have r := Real.sq_sqrt hp.le
    have rp := Real.sqrt_pos.mpr hp
    field_simp
    ring_nf
    rw [r]
    linear_combination (d-1)*e⟩
  have a : f.p X = 0 := by
    simp only [Chart.p,f,m,real_inner_smul_left,inner_add_left,xx,yx]
    field_simp;ring
  have b : f.p Y = 0 := by
    simp only [Chart.p,f,m,real_inner_smul_left,inner_add_left,yy,xy]
    field_simp;ring
  have g : f.b X = -1 := by
    simp only [Chart.b,f,n,real_inner_smul_left,inner_sub_left,xx,yx]
    field_simp;ring
  have j : f.b Y = 1 := by
    simp only [Chart.b,f,n,real_inner_smul_left,inner_sub_left,yy,xy]
    field_simp;ring
  have k := f.circle hx
  have l := f.circle hy
  rw [a,g] at k
  rw [b,j] at l
  refine ⟨f,a,b,g,j,by nlinarith,by nlinarith,?_,?_⟩
  · simp only [Chart.c,f,real_inner_smul_left]
    exact mul_nonneg (by positivity) uz
  · intro w
    simp only [Chart.p,f,m,real_inner_smul_left,inner_add_left,xx,yx]
    field_simp;ring
end
end T31.Neighbor
