module
public import T31.Goals
public import T31.Pilot.RimShift

/-!
# Tours around a vertex

`tours` and `covers` prove the statements `Tours` and `Covers` of `T31.Goals`: the neighbours of a vertex
can be visited from every starting point in both directions, and the search covers the hull.
-/

@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset T31.Search.Surface
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {Y : Config} {A : Faceted Y} {i : T31.Label} {v : ℕ → T31.Label} {r : Bool}

theorem tourOf (h : Invoice.Tour A i r v) : Tour A i v r := by
  have cycle : v (deg A i) = v 0 := by
    have e := (h.wrap (deg A i)).symm
    rw [Nat.mod_self] at e
    exact e
  refine ⟨h.edge,?_,cycle,h.sum,?_⟩
  · intro j
    cases r
    · exact h.next j
    · exact h.back j
  intro f
  cases r
  · exact h.sum _
  · rw [h.sum]
    have e := sum_range_succ' (fun j => f (v j)) (deg A i)
    rw [sum_range_succ,cycle] at e
    exact add_right_cancel e

theorem tours : Tours := by
  intro Y A i w _ h k r
  exact tourOf (Invoice.rotated h k r)

theorem covers : Covers := by
  intro Y A a p ready fees M o t g σ
  exact Invoice.coverOfSeen a p ready o g σ fees

theorem Tour.startEdge (h : Tour A i v r) (j : ℕ) : A.Edge i (start v r j) := by
  cases r
  · exact h.edge _
  · exact h.edge _

theorem Tour.radii (h : Tour A i v r) (P : Words.Plan) (j : ℕ) :
    let s := orient (P.face A i (start v r j)) r
    s.v = chord Y i (v j) ∧ s.u = chord Y i (v (j+1)) := by
  have eq := h.face j
  unfold Words.Plan.face
  rw [eq]
  cases r
  · exact ⟨rfl,norm_sub_rev _ _⟩
  · exact ⟨norm_sub_rev _ _,rfl⟩

def bins (Y : Config) (i : T31.Label) (v : ℕ → T31.Label) (bin : ℝ → ℕ) (j : ℕ) :=
  bin (chord Y i (v j))

theorem Tour.bins_valid (h : Tour A i v r) {bin : ℝ → ℕ} (limit : ∀ s, bin s < 48)
    {n : ℕ} (len : deg A i = n) :
    (∀ j<n, bins Y i v bin j < 48) ∧ bins Y i v bin n = bins Y i v bin 0 := by
  subst n
  exact ⟨fun _ _ => limit _,by unfold bins; rw [h.wrap]⟩

end G16.Bridge
end
