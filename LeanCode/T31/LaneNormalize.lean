module
public import T31.JumpMesh

@[expose] public section
namespace T31.One.Lane
open Face Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 650000

def spanJet (l h : ℝ) : Jet :=
  ⟨fun t => mixR t l h,fun _ => h-l,fun _ => 0⟩

theorem span_at (l h t : ℝ) : (spanJet l h).At t := by
  constructor
  · apply ((((hasDerivAt_id' t).const_sub 1).mul_const l).add ((hasDerivAt_id' t).mul_const h)).congr_deriv
    dsimp [spanJet]; ring
  · exact hasDerivAt_const _ _

def deficit (c l h : ℝ) (P : Jet) : Jet :=
  (Jet.constant c).add (Jet.scale (-scale) (P.comp (spanJet l h)))
theorem deficit_at {P : Jet} {l h t : ℝ} (c : ℝ) (d : P.At (mixR t l h)) :
    (deficit c l h P).At t :=
  (Jet.constant_at _ _).add ((d.comp (span_at l h t)).scale _)

theorem deficit_val (c l h t : ℝ) (P : Jet) :
    (deficit c l h P).v t = c-scale*P.v (mixR t l h) := by
  dsimp [deficit,Jet.add,Jet.constant,Jet.scale,Jet.comp,spanJet]
  ring

theorem deficit_d (c l h t : ℝ) (P : Jet) :
    (deficit c l h P).d t = -scale*(h-l)*P.d (mixR t l h) := by
  dsimp [deficit,Jet.add,Jet.constant,Jet.scale,Jet.comp,spanJet]
  ring

theorem deficit_dd (c l h t : ℝ) (P : Jet) :
    (deficit c l h P).dd t = -scale*(h-l)^2*P.dd (mixR t l h) := by
  dsimp [deficit,Jet.add,Jet.constant,Jet.scale,Jet.comp,spanJet]
  ring

/-- All branch derivatives are in the physical chord. The slope changes
are positive parts or upper bounds on those parts. Only the coordinates
b in the knot set are normalized to the unit interval. -/
structure SpanData (F : ℝ → ℝ) (l h C cost : ℝ) (s : Finset ℝ) (J : ℝ → ℝ) : Prop where
  width : l < h
  cont : ContinuousOn F (Icc 0 1)
  knots : ∀ b ∈ s, b ∈ Ioo (0:ℝ) 1
  nonneg : ∀ b ∈ s, 0 ≤ J b
  spans : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ s → ∃ P : Jet, P.dd (mixR t l h) ≤ C ∧
    ∀ᶠ x in 𝓝 t, P.At (mixR x l h) ∧ F x = P.v (mixR x l h)
  knots_at : ∀ b ∈ s, ∃ P Q : Jet,
    P.At (mixR b l h) ∧ Q.At (mixR b l h) ∧ F b = P.v (mixR b l h) ∧ F b = Q.v (mixR b l h) ∧
    (∀ᶠ x in 𝓝[<] b, F x = P.v (mixR x l h)) ∧ (∀ᶠ x in 𝓝[>] b, F x = Q.v (mixR x l h)) ∧
    Q.d (mixR b l h)-P.d (mixR b l h) ≤ J b
  paid : (∑ b ∈ s, scale * (h-l) * J b * b * (1-b)) ≤ cost

theorem SpanData.mesh {F : ℝ → ℝ} {l h C a cost : ℝ} {s : Finset ℝ} {J : ℝ → ℝ}
    (d : SpanData F l h C cost s J) (c : ℝ)
    (curve : scale*(h-l)^2 * C / 2 ≤ a) : MeshLine (fun t => c-scale*F t) a cost := by
  have ds := sub_pos.mpr d.width
  have sp : 0 < scale := by norm_num [scale]
  refine ⟨s,fun b => scale*(h-l)*J b,?_,d.paid⟩
  apply Pieces.to_piecewise
  refine ⟨continuousOn_const.sub (continuousOn_const.mul d.cont),d.knots,?_,?_,?_⟩
  · intro b hb
    exact mul_nonneg (mul_pos sp ds).le (d.nonneg b hb)
  · intro t h1 h2
    obtain ⟨P,curv,near⟩ := d.spans t h1 h2
    refine ⟨deficit c l h P,?_,?_⟩
    · rw [deficit_dd]
      linarith only [curve,mul_le_mul_of_nonneg_left curv
        (show 0 ≤ scale*(h-l)^2 from by positivity)]
    · filter_upwards [near] with x hx
      exact ⟨deficit_at c hx.1,by rw [deficit_val,hx.2]⟩
  · intro b hb
    obtain ⟨P,Q,p,q,ep,eq,left,right,jump⟩ := d.knots_at b hb
    refine ⟨deficit c l h P,deficit c l h Q,deficit_at c p,deficit_at c q,
      by rw [deficit_val,ep],by rw [deficit_val,eq],?_,?_,?_⟩
    · filter_upwards [left] with x hx; rw [deficit_val,hx]
    · filter_upwards [right] with x hx; rw [deficit_val,hx]
    · rw [deficit_d,deficit_d]
      linarith only [mul_le_mul_of_nonneg_left jump (mul_pos sp ds).le]
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
