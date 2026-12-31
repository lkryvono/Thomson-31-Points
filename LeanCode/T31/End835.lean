module
public import T31.Certificates.QRest.QRest
public import T31.Certificates.Order.Order8

/-!
`end_order` says that the end points of the search are the 835 triangulations of the list `roster8`, in the
same order.
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 35000
namespace T31.Exit6
open NetPaid
public theorem end_order : rest.ends.words = roster8.map Prod.fst := by
  rw [order8]
  apply eq_of_beq
  decide +kernel
public theorem on_roster : ∀ i ∈ rest.ends.words, i ∈ roster8.map Prod.fst := by
  rw [end_order]
  exact fun _ h => h
end T31.Exit6
