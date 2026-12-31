module
public import T31.TiltFull
public import T31.ReadyA
public import T31.TotalA

/-!
# Prices of the faces, first table

The three side lengths of a face lie in one of 15 × 15 × 15 boxes. `stockPaid` says that the prices of the
table hold in all these boxes, and `delivered` that they form a valid scheme (`Fold31.scheme`).
-/

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31 T31.Labels
namespace G16.ProdA
theorem stockPaid :
    (T31.Trial.Stock.mk whole.g.translate FWage FPrice).Proven src true := by
  have a := Red.done full ready
  have w : whole.W = FWage := hw
  have t : whole.T = FPrice := ht
  rw [G16.Trial.Program.stock,w,t] at a
  exact a
theorem rootPaid (i j k : Fin 15) :
    (T31.Trial.Stock.mk whole.g.translate FWage FPrice).Witness src true i.val j.val k.val := by
  have a := Red.each full ready i.isLt j.isLt k.isLt
  have w : whole.W = FWage := hw
  have t : whole.T = FPrice := ht
  rw [G16.Trial.Program.stock,w,t] at a
  exact a
theorem delivered : ∃ r t, (Fold31.scheme r t).Valid :=
  T31.CalA.closeT whole.g.translate zone nodes stockPaid
end G16.ProdA
