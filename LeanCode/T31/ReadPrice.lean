module
public import T31.Redeem13
public import T31.BindMat
@[expose] public section
noncomputable section
namespace G16.Production
open T31 T31.Words TraceUse
/-- Data obligations at a single slot. The equality between the DP
matrix and the selected radial fee is a conclusion, not an input. -/
structure Address (r : Place) (d : Stock) (K i j : ℕ) (t : Toll.Target) : Prop where
  localSlot : r.At d ((d.a r.pair).rate.cost r.p r.q (r.j d))
  pair : r.pair = t.pair K i j
  line : r.j d = t.u
  first : r.p = t.p
  last : r.q = t.q
variable {r : Place} {d : Stock} {K i j : ℕ} {t : Toll.Target} {targets : List Toll.Target}
theorem atPrice (h : Toll.Target.Pass d.a K targets) (m : t ∈ targets)
    (hi : i<K) (hj : j<K) (s : Address r d K i j t) : r.At d (mat t.J i j) := by
  have e : mat t.J i j = (d.a r.pair).rate.cost r.p r.q (r.j d) := by
    rw [s.pair,s.line,s.first,s.last]
    exact h _ m _ _ hi hj
  rw [e]
  exact s.localSlot

theorem read_matrix (h : Toll.Target.Pass d.a K targets) (m : t ∈ targets)
    (hi : i<K) (hj : j<K) {b : Radials} {w : ℕ → Pane.Inputs}
    {s : Words.Sector} {z : ℕ} {tr : Axes.Trace}
    (selection : tr.Selection b.T b.L s z) (aligned : Aligned b tr)
    (atSlots : ∀ a c f, ∃ r : Place, Address r d K i j t ∧ tr.data a c f = r.read d w) :
    Selected b d w s z (mat t.J i j) := by
  refine ⟨tr,selection,aligned,?_⟩
  intro a c f
  obtain ⟨u,v,e⟩ := atSlots a c f
  exact ⟨u,atPrice h m hi hj v,e⟩
end G16.Production
end
