module
public import T31.Pilot.Delivered
public import T31.Certificates.Pilot.ClearedD0_0_0
public import T31.Certificates.Pilot.ClearedD1_0_0
public import T31.Certificates.Pilot.ClearedD2_0_0
public import T31.Certificates.Pilot.ClearedD3_0_0
public import T31.Certificates.Pilot.ClearedD4_0_0
public import T31.Certificates.Pilot.ClearedD5_0_0
public import T31.Certificates.Pilot.ClearedD6_0_0
public import T31.Certificates.Pilot.ClearedD0_1_0
public import T31.Certificates.Pilot.ClearedD1_1_0
public import T31.Certificates.Pilot.ClearedD2_1_0
public import T31.Certificates.Pilot.ClearedD3_1_0
public import T31.Certificates.Pilot.ClearedD4_1_0
public import T31.Certificates.Pilot.ClearedD5_1_0
public import T31.Certificates.Pilot.ClearedD6_1_0
public import T31.Certificates.Pilot.ClearedD0_2_0
public import T31.Certificates.Pilot.ClearedD1_2_0
public import T31.Certificates.Pilot.ClearedD2_2_0
public import T31.Certificates.Pilot.ClearedD3_2_0
public import T31.Certificates.Pilot.ClearedD4_2_0
public import T31.Certificates.Pilot.ClearedD5_2_0
public import T31.Certificates.Pilot.ClearedD6_2_0
public import T31.Certificates.Pilot.ClearedD0_3_0
public import T31.Certificates.Pilot.ClearedD1_3_0
public import T31.Certificates.Pilot.ClearedD2_3_0
public import T31.Certificates.Pilot.ClearedD3_3_0
public import T31.Certificates.Pilot.ClearedD4_3_0
public import T31.Certificates.Pilot.ClearedD5_3_0
public import T31.Certificates.Pilot.ClearedD6_3_0
public import T31.Certificates.Pilot.ClearedD0_4_0
public import T31.Certificates.Pilot.ClearedD1_4_0
public import T31.Certificates.Pilot.ClearedD2_4_0
public import T31.Certificates.Pilot.ClearedD3_4_0
public import T31.Certificates.Pilot.ClearedD4_4_0
public import T31.Certificates.Pilot.ClearedD5_4_0
public import T31.Certificates.Pilot.ClearedD0_5_0
public import T31.Certificates.Pilot.ClearedD1_5_0
public import T31.Certificates.Pilot.ClearedD2_5_0
public import T31.Certificates.Pilot.ClearedD3_5_0
public import T31.Certificates.Pilot.ClearedD4_5_0
public import T31.Certificates.Pilot.ClearedD5_5_0
public import T31.Certificates.Pilot.ClearedD0_6_0
public import T31.Certificates.Pilot.ClearedD1_6_0
public import T31.Certificates.Pilot.ClearedD2_6_0
public import T31.Certificates.Pilot.ClearedD3_6_0
public import T31.Certificates.Pilot.ClearedD4_6_0
public import T31.Certificates.Pilot.ClearedD0_7_0
public import T31.Certificates.Pilot.ClearedD1_7_0
public import T31.Certificates.Pilot.ClearedD0_0_1
public import T31.Certificates.Pilot.ClearedD1_0_1
public import T31.Certificates.Pilot.ClearedD2_0_1
public import T31.Certificates.Pilot.ClearedD3_0_1
public import T31.Certificates.Pilot.ClearedD4_0_1
public import T31.Certificates.Pilot.ClearedD5_0_1
public import T31.Certificates.Pilot.ClearedD6_0_1
public import T31.Certificates.Pilot.ClearedD0_1_1
public import T31.Certificates.Pilot.ClearedD1_1_1
public import T31.Certificates.Pilot.ClearedD2_1_1
public import T31.Certificates.Pilot.ClearedD3_1_1
public import T31.Certificates.Pilot.ClearedD4_1_1
public import T31.Certificates.Pilot.ClearedD5_1_1
public import T31.Certificates.Pilot.ClearedD0_2_1
public import T31.Certificates.Pilot.ClearedD1_2_1
public import T31.Certificates.Pilot.ClearedD2_2_1
public import T31.Certificates.Pilot.ClearedD3_2_1
public import T31.Certificates.Pilot.ClearedD4_2_1
public import T31.Certificates.Pilot.ClearedD5_2_1
public import T31.Certificates.Pilot.ClearedD0_3_1
public import T31.Certificates.Pilot.ClearedD1_3_1
public import T31.Certificates.Pilot.ClearedD2_3_1
public import T31.Certificates.Pilot.ClearedD3_3_1
public import T31.Certificates.Pilot.ClearedD4_3_1

/-!
# The list of the 71 classes

`inventory` lists the checks of the 71 classes, and `allIDs` says that no class is missing. `finalSearch`
derives the theorem from the list of the possible classes, the prices of the stars, and the boxes of edge
lengths.
-/

@[expose] public section
noncomputable section
namespace T31.Solve.Prepaid
open Assembly Labels Assembly.Production NetPaid Thomson31
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
def inventory : List ClassCheck := [Paid.C0_0_0.entry,
Paid.C1_0_0.entry,
Paid.C2_0_0.entry,
Paid.C3_0_0.entry,
Paid.C4_0_0.entry,
Paid.C5_0_0.entry,
Paid.C6_0_0.entry,
Paid.C0_1_0.entry,
Paid.C1_1_0.entry,
Paid.C2_1_0.entry,
Paid.C3_1_0.entry,
Paid.C4_1_0.entry,
Paid.C5_1_0.entry,
Paid.C6_1_0.entry,
Paid.C0_2_0.entry,
Paid.C1_2_0.entry,
Paid.C2_2_0.entry,
Paid.C3_2_0.entry,
Paid.C4_2_0.entry,
Paid.C5_2_0.entry,
Paid.C6_2_0.entry,
Paid.C0_3_0.entry,
Paid.C1_3_0.entry,
Paid.C2_3_0.entry,
Paid.C3_3_0.entry,
Paid.C4_3_0.entry,
Paid.C5_3_0.entry,
Paid.C6_3_0.entry,
Paid.C0_4_0.entry,
Paid.C1_4_0.entry,
Paid.C2_4_0.entry,
Paid.C3_4_0.entry,
Paid.C4_4_0.entry,
Paid.C5_4_0.entry,
Paid.C0_5_0.entry,
Paid.C1_5_0.entry,
Paid.C2_5_0.entry,
Paid.C3_5_0.entry,
Paid.C4_5_0.entry,
Paid.C5_5_0.entry,
Paid.C0_6_0.entry,
Paid.C1_6_0.entry,
Paid.C2_6_0.entry,
Paid.C3_6_0.entry,
Paid.C4_6_0.entry,
Paid.C0_7_0.entry,
Paid.C1_7_0.entry,
Paid.C0_0_1.entry,
Paid.C1_0_1.entry,
Paid.C2_0_1.entry,
Paid.C3_0_1.entry,
Paid.C4_0_1.entry,
Paid.C5_0_1.entry,
Paid.C6_0_1.entry,
Paid.C0_1_1.entry,
Paid.C1_1_1.entry,
Paid.C2_1_1.entry,
Paid.C3_1_1.entry,
Paid.C4_1_1.entry,
Paid.C5_1_1.entry,
Paid.C0_2_1.entry,
Paid.C1_2_1.entry,
Paid.C2_2_1.entry,
Paid.C3_2_1.entry,
Paid.C4_2_1.entry,
Paid.C5_2_1.entry,
Paid.C0_3_1.entry,
Paid.C1_3_1.entry,
Paid.C2_3_1.entry,
Paid.C3_3_1.entry,
Paid.C4_3_1.entry]
theorem allIDs : inventory.map ClassCheck.number = ledger := by decide +kernel
theorem allFaces : Prices16 inventory := freeCons (x:=Paid.C0_0_0.entry) True.intro (freeCons (x:=Paid.C1_0_0.entry) True.intro (freeCons (x:=Paid.C2_0_0.entry) True.intro (freeCons (x:=Paid.C3_0_0.entry) True.intro (freeCons (x:=Paid.C4_0_0.entry) True.intro (freeCons (x:=Paid.C5_0_0.entry) True.intro (freeCons (x:=Paid.C6_0_0.entry) True.intro (freeCons (x:=Paid.C0_1_0.entry) True.intro (freeCons (x:=Paid.C1_1_0.entry) True.intro (freeCons (x:=Paid.C2_1_0.entry) True.intro (freeCons (x:=Paid.C3_1_0.entry) True.intro (freeCons (x:=Paid.C4_1_0.entry) True.intro (freeCons (x:=Paid.C5_1_0.entry) True.intro (freeCons (x:=Paid.C6_1_0.entry) True.intro (freeCons (x:=Paid.C0_2_0.entry) True.intro (freeCons (x:=Paid.C1_2_0.entry) True.intro (freeCons (x:=Paid.C2_2_0.entry) True.intro (freeCons (x:=Paid.C3_2_0.entry) True.intro (freeCons (x:=Paid.C4_2_0.entry) True.intro (freeCons (x:=Paid.C5_2_0.entry) True.intro (freeCons (x:=Paid.C6_2_0.entry) True.intro (freeCons (x:=Paid.C0_3_0.entry) True.intro (freeCons (x:=Paid.C1_3_0.entry) True.intro (freeCons (x:=Paid.C2_3_0.entry) True.intro (freeCons (x:=Paid.C3_3_0.entry) True.intro (freeCons (x:=Paid.C4_3_0.entry) True.intro (freeCons (x:=Paid.C5_3_0.entry) True.intro (freeCons (x:=Paid.C6_3_0.entry) True.intro (freeCons (x:=Paid.C0_4_0.entry) True.intro (freeCons (x:=Paid.C1_4_0.entry) True.intro (freeCons (x:=Paid.C2_4_0.entry) True.intro (freeCons (x:=Paid.C3_4_0.entry) True.intro (freeCons (x:=Paid.C4_4_0.entry) True.intro (freeCons (x:=Paid.C5_4_0.entry) True.intro (freeCons (x:=Paid.C0_5_0.entry) True.intro (freeCons (x:=Paid.C1_5_0.entry) True.intro (freeCons (x:=Paid.C2_5_0.entry) True.intro (freeCons (x:=Paid.C3_5_0.entry) True.intro (freeCons (x:=Paid.C4_5_0.entry) True.intro (freeCons (x:=Paid.C5_5_0.entry) True.intro (freeCons (x:=Paid.C0_6_0.entry) True.intro (freeCons (x:=Paid.C1_6_0.entry) True.intro (freeCons (x:=Paid.C2_6_0.entry) True.intro (freeCons (x:=Paid.C3_6_0.entry) True.intro (freeCons (x:=Paid.C4_6_0.entry) True.intro (freeCons (x:=Paid.C0_7_0.entry) True.intro (freeCons (x:=Paid.C1_7_0.entry) True.intro (freeCons (x:=Paid.C0_0_1.entry) True.intro (freeCons (x:=Paid.C1_0_1.entry) True.intro (freeCons (x:=Paid.C2_0_1.entry) True.intro (freeCons (x:=Paid.C3_0_1.entry) True.intro (freeCons (x:=Paid.C4_0_1.entry) True.intro (freeCons (x:=Paid.C5_0_1.entry) True.intro (freeCons (x:=Paid.C6_0_1.entry) True.intro (freeCons (x:=Paid.C0_1_1.entry) True.intro (freeCons (x:=Paid.C1_1_1.entry) True.intro (freeCons (x:=Paid.C2_1_1.entry) True.intro (freeCons (x:=Paid.C3_1_1.entry) True.intro (freeCons (x:=Paid.C4_1_1.entry) True.intro (freeCons (x:=Paid.C5_1_1.entry) True.intro (freeCons (x:=Paid.C0_2_1.entry) True.intro (freeCons (x:=Paid.C1_2_1.entry) True.intro (freeCons (x:=Paid.C2_2_1.entry) True.intro (freeCons (x:=Paid.C3_2_1.entry) True.intro (freeCons (x:=Paid.C4_2_1.entry) True.intro (freeCons (x:=Paid.C5_2_1.entry) True.intro (freeCons (x:=Paid.C0_3_1.entry) True.intro (freeCons (x:=Paid.C1_3_1.entry) True.intro (freeCons (x:=Paid.C2_3_1.entry) True.intro (freeCons (x:=Paid.C3_3_1.entry) True.intro (freeCons (x:=Paid.C4_3_1.entry) True.intro (freeNil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem released (p : Plan) (last : Last p) (fees : Prices13 inventory) :
    ∀ i ∈ inventory.map ClassCheck.number, Done (Shelf.complete p) i :=
  checkedClasses inventory p last fees allFaces
theorem finalSearch (p : Plan) (counts : Counts)
    (p13 : Prices13 inventory)
    (near : ∃ q T, Labels.TableOK Labels.nearA q T)
    (paid : Group8 roster8) : Thomson31.Statement :=
  delivered inventory allIDs p counts p13 allFaces near paid
end T31.Solve.Prepaid
end
