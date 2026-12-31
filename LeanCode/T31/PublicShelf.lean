module
public import T31.X3RouteBook
public import T31.Certificates.QRest.QRest
public import T31.LateKeys
public import T31.Certificates.QIndexC.QIndexC1_1_1
public import T31.Pilot.Register
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace T31.Labels.Shelf
open Assembly T31.Labels.Routing
noncomputable section

def roster (b : Book) : Lists := ⟨b.words ++ later.edge,later.near⟩
theorem sound {b : Book} (h : Sound b) : Good (roster b) := by
  refine ⟨?_,later_good.near⟩
  intro i hi
  rcases List.mem_append.mp hi with m|m
  · obtain ⟨v,rfl,t⟩ := h.2 _ m
    have good : Good (prepend [[v]] later) := by
      apply prepend_good later_good
      simpa using t
    apply good.edge
    change v.code ∈ Labels.codes Plain.Cert.code [[v]] ++ later.edge
    simp [Labels.codes]
  · exact later_good.edge i m

def planOf (b : Book) (p : Plan) := attach p (roster b)
theorem routeOf {b : Book} (s : Sound b) (p : Plan) : Route (planOf b p) := route (sound s) p
theorem pricesOf (b : Book) (p : Plan) (e : ∃ q T, TableOK edge1 q T)
    (n : ∃ q T, TableOK nearA q T) : LabelsOK (planOf b p) := labels p _ e n

def complete (p : Plan) := planOf ProductionBook p

theorem routed (p : Plan) : Route (complete p) := routeOf ProductionGood p
theorem charges (p : Plan) (e : ∃ q T, TableOK edge1 q T)
    (n : ∃ q T, TableOK nearA q T) : LabelsOK (complete p) := pricesOf ProductionBook p e n

theorem included (p : Plan) : ∀ i ∈ ProductionBook.words, i ∈ (complete p).terminals :=
  fun i h => .inr (.inl (List.mem_append_left _ h))
theorem position (p : Plan) {i : ℕ} (h : i < 45132) :
    nameAt ProductionBook i ∈ (complete p).terminals := included p _ (member h)
end
end T31.Labels.Shelf

namespace T31.Exit6
open Labels Assembly
noncomputable section
theorem nearChecked : rest.near.words = Routing.later.near := by
  change rest.near.words = (Labels.Book.ordinaryCodes ++ Labels.Book.pilotCodes ++ Labels.Book.bulkCodes)
  rw [middle_ok]
  apply eq_of_beq
  decide +kernel
theorem edgeChecked : rest.edge.words = Routing.later.edge := by
  apply eq_of_beq
  decide +kernel
theorem inRoute (p : Plan) (last : ∀ w ∈ rest.ends.words, w ∈ p.ends)
    {i : Nat} (e : rest.knows i) : i ∈ (Shelf.complete p).terminals := by
  rcases e with h|h|h|h
  · exact Shelf.included p _ h
  · rw [nearChecked] at h
    exact .inr (.inr h)
  · rw [edgeChecked] at h
    exact .inr (.inl (List.mem_append_right _ h))
  · exact .inl (last _ h)
end
end T31.Exit6

namespace T31.Exit6.C1_1_1
open Assembly Labels
theorem included (p : Plan) : ∀ i ∈ codes, i ∈ (Shelf.complete p).terminals :=
  fun i h => Shelf.included p _ (member i h)
end T31.Exit6.C1_1_1
