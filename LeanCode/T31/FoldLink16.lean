module
public import T31.CalA
public import T31.Fold31

@[expose] public section
namespace T31.CalA
open Lanes Axes Rims
theorem linked (z : ℕ → ℕ) (p : ℕ → ℕ → Axes.Partition) (d : Trial.Book)
    (w : d.W = FWage) (t : d.T = FPrice)
    (ok : d.check ((source z p).signed 5) true = true) :
    (Fold31.scheme (tab.c (source z p).L).price (fee (signs data 5))).Valid := by
  have wages : Lanes.every (fun i => decide (10000000000*Fold31.q i ≤ -2*FP.πup*wage d.W i)) 6 = true := by
    rw [w]
    exact Fold31.wages
  have ans := sound z p d wages ok
  rw [w,t] at ans
  exact ans
end T31.CalA
