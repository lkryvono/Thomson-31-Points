module
public import T31.JumpLine
public import T31.ChordJet

@[expose] public section
/-! Passage from smooth local formulas on a mesh to the hypotheses of
the trilinear checker. At each internal breakpoint both extensions are
evaluated at that very point. -/
namespace T31.One
open Set Filter Face
open scoped Topology
noncomputable section
set_option maxHeartbeats 600000

def MeshLine (f : ℝ → ℝ) (a j : ℝ) :=
  ∃ (s : Finset ℝ) (J : ℝ → ℝ), Jump.Piecewise f s a J ∧
    (∑ b ∈ s, J b*b*(1-b)) ≤ j

structure Pieces (f : ℝ → ℝ) (s : Finset ℝ) (J : ℝ → ℝ) (a : ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  knots : ∀ b ∈ s, b ∈ Ioo (0:ℝ) 1
  nonneg : ∀ b ∈ s, 0 ≤ J b
  spans : ∀ x ∈ Ioo (0:ℝ) 1, x ∉ s → ∃ q : Jet,
    -2*a ≤ q.dd x ∧ ∀ᶠ t in 𝓝 x, q.At t ∧ f t = q.v t
  limits : ∀ b ∈ s, ∃ l r : Jet, l.At b ∧ r.At b ∧ f b = l.v b ∧ f b = r.v b ∧
    (f =ᶠ[𝓝[<] b] l.v) ∧ (f =ᶠ[𝓝[>] b] r.v) ∧ l.d b ≤ r.d b + J b

variable {f : ℝ → ℝ} {a j t : ℝ} {s : Finset ℝ} {J : ℝ → ℝ}

theorem Pieces.to_piecewise (p : Pieces f s J a) : Jump.Piecewise f s a J where
  cont := p.cont
  knots := p.knots
  nonneg := p.nonneg
  smooth := by
    refine ⟨deriv f,deriv (deriv f),?_⟩
    intro x hx c
    obtain ⟨q,b,near⟩ := p.spans x hx c
    have e : f =ᶠ[𝓝 x] q.v := near.mono fun _ h => h.2
    have d := near.self_of_nhds.1
    have d1 := d.1.congr_of_eventuallyEq e
    have h : deriv f =ᶠ[𝓝 x] q.d := by
      filter_upwards [e.deriv,near] with t eq here
      exact eq.trans here.1.1.deriv
    have d2 := d.2.congr_of_eventuallyEq h
    rw [d1.deriv,d2.deriv]
    exact ⟨d1,d2,b⟩
  jumps := by
    intro b hb
    obtain ⟨l,r,dl,dr,el,er,ll,rr,bound⟩ := p.limits b hb
    exact ⟨_,_,dl.1.hasDerivWithinAt.congr_of_eventuallyEq ll el,
      dr.1.hasDerivWithinAt.congr_of_eventuallyEq rr er,bound⟩

theorem MeshLine.atPoint (h : MeshLine f a j) (ht : inside t) : along f t a j := by
  obtain ⟨s,J,v,c⟩ := h
  exact along_budget v ht c

theorem lines_of_mesh {F : Cube} {u v w a b c d e g j : ℝ}
    (hu : inside u) (hv : inside v) (hw : inside w) (cost : d+e+g ≤ j)
    (x : ∀ y z : ℝ, inside y → inside z → MeshLine (fun t => F t y z) a d)
    (y : ∀ x z : ℝ, inside x → inside z → MeshLine (fun t => F x t z) b e)
    (z : ∀ x y : ℝ, inside x → inside y → MeshLine (fun t => F x y t) c g) :
    Lines F u v w a b c j := by
  exact ⟨d,e,g,cost,fun _ _ h k => (x _ _ h k).atPoint hu,
    fun _ _ h k => (y _ _ h k).atPoint hv,fun _ _ h k => (z _ _ h k).atPoint hw⟩
end
end T31.One

-- The local theorem audit includes private lemmas.
