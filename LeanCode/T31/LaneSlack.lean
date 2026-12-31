module
public import T31.LaneAngles
public import T31.JumpMesh
public import T31.TwoHeight

@[expose] public section

/-! The penalty in Box.lean bounds the negative second derivative of H
in one chord. This argument allows the straight line interpolation to
leave the feasible part of the box and pays only the uniform penalty. -/
namespace T31.One.Lane
open Face Set
noncomputable section
set_option maxHeartbeats 850000

def lossH (r u v : ℝ) :=
  8*(1-(0.845:ℝ)^2)*(r^2-(Jet.dot.v r-Jet.dot.v u*Jet.dot.v v)) + 2*0.845^2*u^2*v^2
def derivH (r u v : ℝ) :=
  8*(1-(0.845:ℝ)^2)*halfGrad r u v - 2*0.845^2*r*u^2*v^2

theorem slack_d (r u v : ℝ) :
    HasDerivAt (fun t => slack t u v) (derivH r u v) r := by
  apply (((gram_d r u v).const_mul (4*(1-(0.845:ℝ)^2))).sub
    ((((deriv_sq r).const_mul (0.845^2)).mul_const (u^2)).mul_const (v^2))).congr_deriv
  unfold derivH
  ring

theorem derivH_d (r u v : ℝ) :
    HasDerivAt (fun t => derivH t u v) (-lossH r u v) r := by
  apply (((grad_d r u v).const_mul (8*(1-(0.845:ℝ)^2))).sub
    ((((hasDerivAt_id' r).const_mul (2*0.845^2)).mul_const (u^2)).mul_const (v^2))).congr_deriv
  unfold lossH halfCurve
  ring

theorem slack_cycle (r u v : ℝ) : slack r u v = slack u v r := by
  unfold slack gram Δ
  ring

/-- The box may supply any certified upper bound on the positive part
of the negative second derivative, and an upward rounded charge. -/
def Penalized (l h u v j : ℝ) : Prop :=
  l < h ∧ ∃ c : ℝ, 0 ≤ c ∧ (∀ r ∈ Icc l h, lossH r u v ≤ c) ∧
    scale*c*(h-l)^2/8 ≤ j

theorem along_slack {l h u v j t : ℝ} (ht : inside t) (data : Penalized l h u v j) :
    along (fun x => scale * slack (mixR x l h) u v) t 0 j := by
  obtain ⟨lh,c,c0,bd,pay⟩ := data
  have sp : 0 ≤ scale := by norm_num [scale]
  have low := Two.below_chord (f := fun z => -scale * slack z u v)
    (f' := fun z => -scale * derivH z u v) (f'' := fun z => -scale * -lossH z u v)
    (M := scale*c) lh (fun z _ => (slack_d z u v).const_mul _)
    (fun z _ => (derivH_d z u v).const_mul _) (fun z hz => by
      rw [neg_mul_neg];exact mul_le_mul_of_nonneg_left (bd z hz) sp) ht.1 ht.2
  have charge : scale*c/2*(t*(1-t))*(h-l)^2 ≤ j := by
    refine le_trans ?_ pay
    have e : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
    have q := mul_le_mul_of_nonneg_left e
      (show 0 ≤ scale*c*(h-l)^2/2 from by positivity)
    linarith only [q]
  simp only [along,mixR,zero_mul,one_mul,zero_add,add_zero,sub_zero,
    sub_self]
  linarith only [low,charge]

def cubeH (l h : Fin 3 → ℝ) : Cube :=
  fun x y z => scale * slack (mixR x (l 0) (h 0)) (mixR y (l 1) (h 1)) (mixR z (l 2) (h 2))

theorem support_lines {l h : Fin 3 → ℝ} {a b c j u v w : ℝ}
    (hu : inside u) (hv : inside v) (hw : inside w) (cost : a+b+c ≤ j)
    (x : ∀ y z : ℝ, inside y → inside z →
      Penalized (l 0) (h 0) (mixR y (l 1) (h 1)) (mixR z (l 2) (h 2)) a)
    (y : ∀ z x : ℝ, inside z → inside x →
      Penalized (l 1) (h 1) (mixR z (l 2) (h 2)) (mixR x (l 0) (h 0)) b)
    (z : ∀ x y : ℝ, inside x → inside y →
      Penalized (l 2) (h 2) (mixR x (l 0) (h 0)) (mixR y (l 1) (h 1)) c) :
    Lines (cubeH l h) u v w 0 0 0 j := by
  refine ⟨a,b,c,cost,?_,?_,?_⟩
  · intro s t p q;exact along_slack hu (x s t p q)
  · intro s t p q
    have e : (fun d => cubeH l h s d t) = fun d =>
        scale*slack (mixR d (l 1) (h 1)) (mixR t (l 2) (h 2)) (mixR s (l 0) (h 0)) :=
      funext fun _ => congrArg (scale*·) (slack_cycle ..)
    rw [e];exact along_slack hv (y t s q p)
  · intro s t p q
    have e : (fun d => cubeH l h s t d) = fun d =>
        scale*slack (mixR d (l 2) (h 2)) (mixR s (l 0) (h 0)) (mixR t (l 1) (h 1)) :=
      funext fun _ => congrArg (scale*·) (slack_cycle ..).symm
    rw [e];exact along_slack hw (z s t p q)
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
