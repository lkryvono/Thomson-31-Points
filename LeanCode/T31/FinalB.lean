module
public import T31.TiltFull
public import T31.ReadyB
public import T31.TotalB

/-!
# Prices of the faces, second table

The same as `T31.FinalA` for the table `edge1`.
-/

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31 T31.Labels
namespace G16.ProdB
theorem stockPaid :
    (T31.Trial.Stock.mk whole.g.translate X2BW X2BT).Proven src false := by
  have a := Red.done full ready
  have w : whole.W = X2BW := hw
  have t : whole.T = X2BT := ht
  rw [G16.Trial.Program.stock,w,t] at a
  exact a
theorem rootPaid (i j k : Fin 15) :
    (T31.Trial.Stock.mk whole.g.translate X2BW X2BT).Witness src false i.val j.val k.val := by
  have a := Red.each full ready i.isLt j.isLt k.isLt
  have w : whole.W = X2BW := hw
  have t : whole.T = X2BT := ht
  rw [G16.Trial.Program.stock,w,t] at a
  exact a
theorem delivered : ∃ r t, TableOK edge1 r t :=
  T31.CalB.closeT whole.g.translate zone nodes stockPaid
end G16.ProdB
