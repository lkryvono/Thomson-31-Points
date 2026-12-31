module
public import T31.Pilot.ZeroClasses
public import T31.Pilot.Delivered

/-!
# Four classes without prices of stars

`four` completes the search in the classes with the numbers 0, 1, 32 and 33. It needs no prices of stars.
-/

@[expose] public section
noncomputable section
namespace T31.Solve
open Labels Assembly Assembly.Production NetPaid Paid
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

theorem endReady (p : Plan) : Last (endPlan8 p) := by
  intro w hw
  change w ∈ roster8.map Prod.fst
  exact Exit6.end_order ▸ hw

theorem four (p : Plan) : ∀ i ∈ ([0,1,32,33] : List Nat), Done (Shelf.complete (endPlan8 p)) i := by
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact Paid.C0_0_0.free _ (endReady p)
  · exact Paid.C1_0_0.free _ (endReady p)
  · exact Paid.C0_1_0.free _ (endReady p)
  · exact Paid.C1_1_0.free _ (endReady p)
end T31.Solve
end
