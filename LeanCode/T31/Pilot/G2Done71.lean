module
public import T31.Pilot.G2Geometry
public import T31.Pilot.G3Final
public import T31.Pilot.G2No
public import T31.Certificates.Pilot.G2Take2_0_0
public import T31.Certificates.Pilot.G2Take3_0_0
public import T31.Certificates.Pilot.G2Take4_0_0
public import T31.Certificates.Pilot.G2Take5_0_0
public import T31.Certificates.Pilot.G2Take6_0_0
public import T31.Certificates.Pilot.G2Take2_1_0
public import T31.Certificates.Pilot.G2Take3_1_0
public import T31.Certificates.Pilot.G2Take4_1_0
public import T31.Certificates.Pilot.G2Take5_1_0
public import T31.Certificates.Pilot.G2Take6_1_0
public import T31.Certificates.Pilot.G2Take0_2_0
public import T31.Certificates.Pilot.G2Take1_2_0
public import T31.Certificates.Pilot.G2Take2_2_0
public import T31.Certificates.Pilot.G2Take3_2_0
public import T31.Certificates.Pilot.G2Take4_2_0
public import T31.Certificates.Pilot.G2Take5_2_0
public import T31.Certificates.Pilot.G2Take6_2_0
public import T31.Certificates.Pilot.G2Take0_3_0
public import T31.Certificates.Pilot.G2Take1_3_0
public import T31.Certificates.Pilot.G2Take2_3_0
public import T31.Certificates.Pilot.G2Take3_3_0
public import T31.Certificates.Pilot.G2Take4_3_0
public import T31.Certificates.Pilot.G2Take5_3_0
public import T31.Certificates.Pilot.G2Take6_3_0
public import T31.Certificates.Pilot.G2Take0_4_0
public import T31.Certificates.Pilot.G2Take1_4_0
public import T31.Certificates.Pilot.G2Take2_4_0
public import T31.Certificates.Pilot.G2Take3_4_0
public import T31.Certificates.Pilot.G2Take4_4_0
public import T31.Certificates.Pilot.G2Take5_4_0
public import T31.Certificates.Pilot.G2Take0_5_0
public import T31.Certificates.Pilot.G2Take1_5_0
public import T31.Certificates.Pilot.G2Take2_5_0
public import T31.Certificates.Pilot.G2Take3_5_0
public import T31.Certificates.Pilot.G2Take4_5_0
public import T31.Certificates.Pilot.G2Take5_5_0
public import T31.Certificates.Pilot.G2Take0_6_0
public import T31.Certificates.Pilot.G2Take1_6_0
public import T31.Certificates.Pilot.G2Take2_6_0
public import T31.Certificates.Pilot.G2Take3_6_0
public import T31.Certificates.Pilot.G2Take4_6_0
public import T31.Certificates.Pilot.G2Take0_7_0
public import T31.Certificates.Pilot.G2Take1_7_0
public import T31.Certificates.Pilot.G2Take0_0_1
public import T31.Certificates.Pilot.G2Take1_0_1
public import T31.Certificates.Pilot.G2Take2_0_1
public import T31.Certificates.Pilot.G2Take3_0_1
public import T31.Certificates.Pilot.G2Take4_0_1
public import T31.Certificates.Pilot.G2Take5_0_1
public import T31.Certificates.Pilot.G2Take6_0_1
public import T31.Certificates.Pilot.G2Take0_1_1
public import T31.Certificates.Pilot.G2Take1_1_1
public import T31.Certificates.Pilot.G2Take2_1_1
public import T31.Certificates.Pilot.G2Take3_1_1
public import T31.Certificates.Pilot.G2Take4_1_1
public import T31.Certificates.Pilot.G2Take5_1_1
public import T31.Certificates.Pilot.G2Take0_2_1
public import T31.Certificates.Pilot.G2Take1_2_1
public import T31.Certificates.Pilot.G2Take2_2_1
public import T31.Certificates.Pilot.G2Take3_2_1
public import T31.Certificates.Pilot.G2Take4_2_1
public import T31.Certificates.Pilot.G2Take5_2_1
public import T31.Certificates.Pilot.G2Take0_3_1
public import T31.Certificates.Pilot.G2Take1_3_1
public import T31.Certificates.Pilot.G2Take2_3_1
public import T31.Certificates.Pilot.G2Take3_3_1
public import T31.Certificates.Pilot.G2Take4_3_1

/-!
# The search over the triangulations

The convex hull of a minimizer is a triangulation with 31 vertices. The numbers of vertices of each
degree divide these triangulations into classes, and energy bounds leave 71 of 262 classes. `component` joins
the searches in the 71 classes. It derives the theorem from one premise: no box of edge lengths in the
list `roster8` contains a minimizer other than the configuration of the theorem.
-/

@[expose] public section
noncomputable section
namespace T31.Solve.Sealed71
open Labels Labels.Routing Assembly Assembly.Production NetPaid Thomson31
open G16.Bridge G16.Bridge.Check G16.Production Signed31
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 49000

def base31 : Plan := ⟨∅,∅,∅,∅,∅⟩

theorem component
    (boxes : Group8 roster8) : Thomson31.Statement := by
  have count : Counts := census G16.Bridge.counts G16.Bridge.mainGeometry
    (elimination readyRoll dismissed) mainOK lineup
  have pos : Prepaid.PositiveFees catalog31 Signed31.roll :=
    ⟨⟨⟨⟨⟨⟨accepted readyRoll collect2_0_0,accepted readyRoll collect3_0_0⟩,⟨accepted readyRoll collect4_0_0,accepted readyRoll collect5_0_0⟩⟩,⟨⟨accepted readyRoll collect6_0_0,accepted readyRoll collect2_1_0⟩,⟨accepted readyRoll collect3_1_0,accepted readyRoll collect4_1_0⟩⟩⟩,⟨⟨⟨accepted readyRoll collect5_1_0,accepted readyRoll collect6_1_0⟩,⟨accepted readyRoll collect0_2_0,accepted readyRoll collect1_2_0⟩⟩,⟨⟨accepted readyRoll collect2_2_0,accepted readyRoll collect3_2_0⟩,⟨accepted readyRoll collect4_2_0,accepted readyRoll collect5_2_0⟩⟩⟩⟩,⟨⟨⟨⟨accepted readyRoll collect6_2_0,accepted readyRoll collect0_3_0⟩,⟨accepted readyRoll collect1_3_0,accepted readyRoll collect2_3_0⟩⟩,⟨⟨accepted readyRoll collect3_3_0,accepted readyRoll collect4_3_0⟩,⟨accepted readyRoll collect5_3_0,accepted readyRoll collect6_3_0⟩⟩⟩,⟨⟨⟨accepted readyRoll collect0_4_0,accepted readyRoll collect1_4_0⟩,⟨accepted readyRoll collect2_4_0,accepted readyRoll collect3_4_0⟩⟩,⟨⟨accepted readyRoll collect4_4_0,accepted readyRoll collect5_4_0⟩,⟨accepted readyRoll collect0_5_0,⟨accepted readyRoll collect1_5_0,accepted readyRoll collect2_5_0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨accepted readyRoll collect3_5_0,accepted readyRoll collect4_5_0⟩,⟨accepted readyRoll collect5_5_0,accepted readyRoll collect0_6_0⟩⟩,⟨⟨accepted readyRoll collect1_6_0,accepted readyRoll collect2_6_0⟩,⟨accepted readyRoll collect3_6_0,accepted readyRoll collect4_6_0⟩⟩⟩,⟨⟨⟨accepted readyRoll collect0_7_0,accepted readyRoll collect1_7_0⟩,⟨accepted readyRoll collect0_0_1,accepted readyRoll collect1_0_1⟩⟩,⟨⟨accepted readyRoll collect2_0_1,accepted readyRoll collect3_0_1⟩,⟨accepted readyRoll collect4_0_1,⟨accepted readyRoll collect5_0_1,accepted readyRoll collect6_0_1⟩⟩⟩⟩⟩,⟨⟨⟨⟨accepted readyRoll collect0_1_1,accepted readyRoll collect1_1_1⟩,⟨accepted readyRoll collect2_1_1,accepted readyRoll collect3_1_1⟩⟩,⟨⟨accepted readyRoll collect4_1_1,accepted readyRoll collect5_1_1⟩,⟨accepted readyRoll collect0_2_1,accepted readyRoll collect1_2_1⟩⟩⟩,⟨⟨⟨accepted readyRoll collect2_2_1,accepted readyRoll collect3_2_1⟩,⟨accepted readyRoll collect4_2_1,accepted readyRoll collect5_2_1⟩⟩,⟨⟨accepted readyRoll collect0_3_1,accepted readyRoll collect1_3_1⟩,⟨accepted readyRoll collect2_3_1,⟨accepted readyRoll collect3_3_1,accepted readyRoll collect4_3_1⟩⟩⟩⟩⟩⟩⟩
  exact Prepaid.finalSearch base31 count (Prepaid.allStars loaded G16.Bridge.geometry pos backed) G16.ProdC.delivered boxes
end T31.Solve.Sealed71
end
