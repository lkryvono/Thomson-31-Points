module
public import T31.Pilot.Complete
public import T31.End835
public import T31.FinalA
public import T31.FinalB

/-!
`delivered` derives the theorem from the list of the possible classes, the prices of the stars (`Prices13`)
and of the faces (`Prices16`) in the 71 classes, and the boxes of edge lengths. The first two tables of the
prices of the faces are inserted here.
-/

@[expose] public section
noncomputable section
namespace T31.Solve
open Labels Assembly Assembly.Production NetPaid Thomson31
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

theorem foldBasis : ∃ r t, (Fold31.scheme r t).Valid := G16.ProdA.delivered

theorem delivered (xs : List ClassCheck) (ids : xs.map ClassCheck.number = ledger)
    (p : Plan) (counts : Counts)
    (p13 : Prices13 xs) (p16 : Prices16 xs)
    (near : ∃ q T, Labels.TableOK Labels.nearA q T)
    (paid : Group8 roster8) : Thomson31.Statement :=
  assemble xs ids p counts Exit6.end_order p13 p16 G16.ProdB.delivered near paid

end T31.Solve
end
