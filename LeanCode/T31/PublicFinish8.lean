module
public import T31.Wrap8
public import T31.Pilot.Register
public import T31.Close15

@[expose] public section
namespace T31.Assembly.Production
open T31.NetPaid CaseGeometry Thomson31
set_option Elab.async false
set_option maxHeartbeats 1300000
noncomputable section

def Sources8 := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.Sources A

theorem liveOfJobs8 {s : Plan} (jobs : ∀ i ∈ Solve.ledger, Solve.Done s i) : Live8 s := by
  intro Y A a h
  rw [Solve.exactIDs] at h
  exact jobs _ h A a (Solve.atIndex a)

theorem final8 (s : Plan) (ends : ∀ c ∈ s.ends, c ∈ roster8.map Prod.fst)
    (src : Sources8) (jobs : ∀ i ∈ Solve.ledger, Solve.Done s i)
    (route : Route s) (prices : LabelsOK s) (paid : Group8 roster8) : Thomson31.Statement := by
  have counts : Counts := by
    intro Y A a
    exact Census.receipts a.ready a.minimal (src A a)
  exact finish8 s ends counts (liveOfJobs8 jobs) route prices (payments8 paid)

open Labels.Routing

theorem byLedger8 (p : Plan) (r : Lists) (src : Sources8)
    (fixed : ∀ i ∈ Solve.ledger, Solve.Done (attach (endPlan8 p) r) i)
    (good : Good r) (edge : ∃ q T, Labels.TableOK Labels.edge1 q T)
    (near : ∃ q T, Labels.TableOK Labels.nearA q T)
    (paid : Group8 roster8) : Thomson31.Statement :=
  final8 _ (fun _ h => h) src fixed (route good _) (labels _ _ edge near) paid

end
end T31.Assembly.Production
