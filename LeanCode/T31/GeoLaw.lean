module
meta import T31Reader
public import T31.GeoRoot
public import T31.StarCycle

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed Packed.Star
noncomputable section
variable {A : Hull27.Atlas} {t : Tables31} {σ : Chart} {i j : ℕ}

theorem rotation (G : Ground A t) (σ : Chart) : Rotation (G.target σ) := by
  constructor
  · intro c x h f
    cases f with
    | false =>
      have q := triAt G.pure (G.sphere.rev h.2.2)
      change nm σ (A.turn (pt σ x) (pt σ c))<31 ∧
        (G.target σ).adj c (nm σ (A.turn (pt σ x) (pt σ c))) ∧
        nm σ (A.turn (pt σ c) (pt σ (nm σ (A.turn (pt σ x) (pt σ c)))))=x
      refine ⟨numLt _ _,⟨h.1,numLt _ _,?_⟩,?_⟩
      · rw [pt_nm]
        exact q.b.edge
      · rw [pt_nm,q.b.next,nm_pt _ h.2.1]
    | true =>
      have q := triAt G.pure h.2.2
      change nm σ (A.turn (pt σ c) (pt σ x))<31 ∧
        (G.target σ).adj c (nm σ (A.turn (pt σ c) (pt σ x))) ∧
        nm σ (A.turn (pt σ (nm σ (A.turn (pt σ c) (pt σ x)))) (pt σ c))=x
      refine ⟨numLt _ _,⟨h.1,numLt _ _,?_⟩,?_⟩
      · rw [pt_nm]
        exact G.sphere.rev q.c.edge
      · rw [pt_nm,q.c.next,nm_pt _ h.2.1]
  · intro c x y cx cy xy f
    have e : y=nm σ (A.turn (pt σ c) (pt σ x)) ∨ y=nm σ (A.turn (pt σ x) (pt σ c)) := by
      rcases G.sphere.clique _ _ _ cx.2.2 xy.2.2 (G.sphere.rev cy.2.2) with tri|tri
      · exact .inl (by rw [tri.a.next,nm_pt _ cy.2.1])
      · exact .inr (by rw [tri.b.next,nm_pt _ cy.2.1])
    cases f
    · exact e.symm
    · exact e

end
end T31.Search.Surface
