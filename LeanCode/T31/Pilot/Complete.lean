module
public import T31.Pilot.Agenda
public import T31.PublicFinish8
public import T31.Certificates.Order.Order8

/-!
`assemble` derives the theorem from the checks of the 71 classes, the list of the possible classes, two
tables of prices, and the boxes of edge lengths.
-/

@[expose] public section
noncomputable section
namespace T31.Solve
open Labels Labels.Routing Assembly Assembly.Production NetPaid Thomson31
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

theorem assemble (xs : List ClassCheck) (ids : xs.map ClassCheck.number = ledger)
    (p : Plan) (counts : Counts)
    (ends : Exit6.rest.ends.words = roster8.map Prod.fst)
    (p13 : Prices13 xs) (p16 : Prices16 xs)
    (edge : ∃ q T, Labels.TableOK Labels.edge1 q T)
    (near : ∃ q T, Labels.TableOK Labels.nearA q T)
    (paid : Group8 roster8) : Thomson31.Statement := by
  have last : Last (endPlan8 p) := by
    intro w hw
    change w ∈ roster8.map Prod.fst
    exact ends ▸ hw
  have jobs := fixed xs ids (endPlan8 p) last p13 p16
  exact finish8 _ (fun _ h => h) counts (liveOfJobs8 jobs)
    (route (Shelf.sound Shelf.ProductionGood) _) (labels _ _ edge near) (payments8 paid)

end T31.Solve
end
