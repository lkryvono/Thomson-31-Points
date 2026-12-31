module
public import T31.PublicShelf
public import T31.Pilot.Register
@[expose] public section
noncomputable section
namespace T31.Solve
open Assembly Labels Labels.Routing
set_option Elab.async false
set_option maxHeartbeats 1300000

def Last (p : Plan) := ∀ i ∈ Exit6.rest.ends.words, i ∈ p.ends

structure ClassCheck where
  number : ℕ
  stars : Prop
  faces : Prop
  finish : ∀ p : Plan, Last p → stars → faces → Done (Shelf.complete p) number

def Prices13 (xs : List ClassCheck) : Prop := ∀ x ∈ xs, x.stars
def Prices16 (xs : List ClassCheck) : Prop := ∀ x ∈ xs, x.faces

theorem checkedClasses (xs : List ClassCheck) (p : Plan) (last : Last p)
    (p13 : Prices13 xs) (p16 : Prices16 xs) :
    ∀ i ∈ xs.map ClassCheck.number, Done (Shelf.complete p) i := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  exact x.finish p last (p13 x hx) (p16 x hx)

theorem fixed (xs : List ClassCheck) (exactIDs : xs.map ClassCheck.number = ledger)
    (p : Plan) (last : Last p) (p13 : Prices13 xs) (p16 : Prices16 xs) :
    ∀ i ∈ ledger, Done (attach p (Shelf.roster Shelf.ProductionBook)) i := by
  rw [←exactIDs]
  exact checkedClasses xs p last p13 p16
end T31.Solve
end
