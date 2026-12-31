module
public import T31.Patch16
public import T31.FoldLink16
public import T31.CalB
public import T31.CalC

@[expose] public section
namespace T31
open Trial Lanes Labels Axes
variable (g : Grid) (z : ℕ → ℕ) (p : ℕ → ℕ → Axes.Partition)
theorem CalA.close (h : (Stock.mk g FWage FPrice).Complete ((CalA.source z p).signed 5) true) :
    ∃ r t, (Fold31.scheme r t).Valid := by
  obtain ⟨d,w,t,ok⟩ := Stock.checked _ _ _ h
  exact ⟨_,_,CalA.linked z p d w t ok⟩

theorem CalB.close (h : (Stock.mk g X2BW X2BT).Complete ((CalB.source z p).signed 4) false) :
    ∃ r t, TableOK edge1 r t := by
  obtain ⟨d,w,t,ok⟩ := Stock.checked _ _ _ h
  exact ⟨_,_,CalB.sound z p d w t ok⟩

theorem CalC.close (h : (Stock.mk g X2CW X2CT).Complete ((CalC.source z p).signed 4) false) :
    ∃ r t, TableOK nearA r t := by
  obtain ⟨d,w,t,ok⟩ := Stock.checked _ _ _ h
  exact ⟨_,_,CalC.sound z p d w t ok⟩
end T31
