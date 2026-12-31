module
public import T31.Pilot.G2Pay
public import T31.Pilot.G2Banks
public import T31.Pilot.G3Pay
public import T31.Notices
public import T31.Translate
public import T31.FinalC

/-!
`elimination` and `accepted` turn checked lists of stars (`Refuted`, `Total`) into the statements `Negative`
and `Positive` of `T31.Goals` about the fees in a class.
-/

@[expose] public section
noncomputable section
namespace G16.Bridge.Check
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open T31.Search.Surface.Invoice Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

open Signed31

theorem onMain {D : Catalog} (n : Noted D Signed31.roll) : Noted D mainBook := by
  intro c hc
  exact n c (List.mem_append_left _ (List.mem_append_left _ hc))

theorem elimination (n : Noted catalog31 Signed31.roll) (s : Refuted Receipt31.main) :
    Negative catalog31 mainBook :=
  G16.Bridge.negative G16.Bridge.tours (onMain n) mainOK (dismiss mainOrder s)

theorem accepted {i : ℕ} {a : Menu} (n : Noted catalog31 Signed31.roll) (s : Total i a) :
    Positive catalog31 Signed31.roll i a :=
  G16.Bridge.positive G16.Bridge.tours n backed (s _ signedOrder)

end G16.Bridge.Check
end
