module
import all T31.Fold31
public import T31.SlipList
meta import T31Reader

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open T31 Speed
namespace SlipF1
noncomputable section
loadWage31 "SlipF1.bin"
noncomputable def signed (a i : ℕ) := (Speed.field a 48 i : ℤ)-4398046511104
open T31.Slip Ledger15
noncomputable def loF131 := signed FloorsF131
theorem totalF131 : 0 ≤ bill 131 loF131 + 10*(95738888:ℤ) := by decide +kernel
noncomputable def costF131 := folded Fold31.tags Fold31.q loF131
theorem okRowF131X0 : holds costF131 (RowF131X0,128) = true := by decide +kernel
theorem okRowF131X1 : holds costF131 (RowF131X1,128) = true := by decide +kernel
theorem okRowF131X2 : holds costF131 (RowF131X2,128) = true := by decide +kernel
theorem okRowF131X3 : holds costF131 (RowF131X3,128) = true := by decide +kernel
theorem okRowF131X4 : holds costF131 (RowF131X4,128) = true := by decide +kernel
theorem okRowF131X5 : holds costF131 (RowF131X5,128) = true := by decide +kernel
theorem okRowF131X6 : holds costF131 (RowF131X6,128) = true := by decide +kernel
theorem okRowF131X7 : holds costF131 (RowF131X7,128) = true := by decide +kernel
theorem okRowF131X8 : holds costF131 (RowF131X8,128) = true := by decide +kernel
theorem okRowF131X9 : holds costF131 (RowF131X9,128) = true := by decide +kernel
theorem okRowF131X10 : holds costF131 (RowF131X10,128) = true := by decide +kernel
theorem okRowF131X11 : holds costF131 (RowF131X11,128) = true := by decide +kernel
theorem okRowF131X12 : holds costF131 (RowF131X12,128) = true := by decide +kernel
theorem okRowF131X13 : holds costF131 (RowF131X13,128) = true := by decide +kernel
theorem okRowF131X14 : holds costF131 (RowF131X14,128) = true := by decide +kernel
theorem okRowF131X15 : holds costF131 (RowF131X15,128) = true := by decide +kernel
theorem okRowF131X16 : holds costF131 (RowF131X16,100) = true := by decide +kernel
noncomputable def pageF131 : Blocks := [(RowF131X0,128),(RowF131X1,128),(RowF131X2,128),(RowF131X3,128),(RowF131X4,128),(RowF131X5,128),(RowF131X6,128),(RowF131X7,128),(RowF131X8,128),(RowF131X9,128),(RowF131X10,128),(RowF131X11,128),(RowF131X12,128),(RowF131X13,128),(RowF131X14,128),(RowF131X15,128),(RowF131X16,100)]
theorem verifiedF131 : pageF131.all (holds costF131) = true := by
  simp only [pageF131,List.all_cons,List.all_nil,Bool.and_true,okRowF131X0,okRowF131X1,okRowF131X2,okRowF131X3,okRowF131X4,okRowF131X5,okRowF131X6,okRowF131X7,okRowF131X8,okRowF131X9,okRowF131X10,okRowF131X11,okRowF131X12,okRowF131X13,okRowF131X14,okRowF131X15,okRowF131X16]
noncomputable def loF163 := signed FloorsF163
theorem totalF163 : 0 ≤ bill 163 loF163 + 10*(102408784:ℤ) := by decide +kernel
noncomputable def costF163 := folded Fold31.tags Fold31.q loF163
theorem okRowF163X0 : holds costF163 (RowF163X0,128) = true := by decide +kernel
theorem okRowF163X1 : holds costF163 (RowF163X1,128) = true := by decide +kernel
theorem okRowF163X2 : holds costF163 (RowF163X2,128) = true := by decide +kernel
theorem okRowF163X3 : holds costF163 (RowF163X3,128) = true := by decide +kernel
theorem okRowF163X4 : holds costF163 (RowF163X4,128) = true := by decide +kernel
theorem okRowF163X5 : holds costF163 (RowF163X5,128) = true := by decide +kernel
theorem okRowF163X6 : holds costF163 (RowF163X6,128) = true := by decide +kernel
theorem okRowF163X7 : holds costF163 (RowF163X7,128) = true := by decide +kernel
theorem okRowF163X8 : holds costF163 (RowF163X8,128) = true := by decide +kernel
theorem okRowF163X9 : holds costF163 (RowF163X9,128) = true := by decide +kernel
theorem okRowF163X10 : holds costF163 (RowF163X10,128) = true := by decide +kernel
theorem okRowF163X11 : holds costF163 (RowF163X11,128) = true := by decide +kernel
theorem okRowF163X12 : holds costF163 (RowF163X12,128) = true := by decide +kernel
theorem okRowF163X13 : holds costF163 (RowF163X13,128) = true := by decide +kernel
theorem okRowF163X14 : holds costF163 (RowF163X14,128) = true := by decide +kernel
theorem okRowF163X15 : holds costF163 (RowF163X15,128) = true := by decide +kernel
theorem okRowF163X16 : holds costF163 (RowF163X16,128) = true := by decide +kernel
theorem okRowF163X17 : holds costF163 (RowF163X17,97) = true := by decide +kernel
noncomputable def pageF163 : Blocks := [(RowF163X0,128),(RowF163X1,128),(RowF163X2,128),(RowF163X3,128),(RowF163X4,128),(RowF163X5,128),(RowF163X6,128),(RowF163X7,128),(RowF163X8,128),(RowF163X9,128),(RowF163X10,128),(RowF163X11,128),(RowF163X12,128),(RowF163X13,128),(RowF163X14,128),(RowF163X15,128),(RowF163X16,128),(RowF163X17,97)]
theorem verifiedF163 : pageF163.all (holds costF163) = true := by
  simp only [pageF163,List.all_cons,List.all_nil,Bool.and_true,okRowF163X0,okRowF163X1,okRowF163X2,okRowF163X3,okRowF163X4,okRowF163X5,okRowF163X6,okRowF163X7,okRowF163X8,okRowF163X9,okRowF163X10,okRowF163X11,okRowF163X12,okRowF163X13,okRowF163X14,okRowF163X15,okRowF163X16,okRowF163X17]
noncomputable def loF132 := signed FloorsF132
theorem totalF132 : 0 ≤ bill 132 loF132 + 10*(99950688:ℤ) := by decide +kernel
noncomputable def costF132 := folded Fold31.tags Fold31.q loF132
theorem okRowF132X0 : holds costF132 (RowF132X0,128) = true := by decide +kernel
theorem okRowF132X1 : holds costF132 (RowF132X1,128) = true := by decide +kernel
theorem okRowF132X2 : holds costF132 (RowF132X2,128) = true := by decide +kernel
theorem okRowF132X3 : holds costF132 (RowF132X3,128) = true := by decide +kernel
theorem okRowF132X4 : holds costF132 (RowF132X4,128) = true := by decide +kernel
theorem okRowF132X5 : holds costF132 (RowF132X5,128) = true := by decide +kernel
theorem okRowF132X6 : holds costF132 (RowF132X6,128) = true := by decide +kernel
theorem okRowF132X7 : holds costF132 (RowF132X7,128) = true := by decide +kernel
theorem okRowF132X8 : holds costF132 (RowF132X8,128) = true := by decide +kernel
theorem okRowF132X9 : holds costF132 (RowF132X9,128) = true := by decide +kernel
theorem okRowF132X10 : holds costF132 (RowF132X10,128) = true := by decide +kernel
theorem okRowF132X11 : holds costF132 (RowF132X11,128) = true := by decide +kernel
theorem okRowF132X12 : holds costF132 (RowF132X12,128) = true := by decide +kernel
theorem okRowF132X13 : holds costF132 (RowF132X13,128) = true := by decide +kernel
theorem okRowF132X14 : holds costF132 (RowF132X14,128) = true := by decide +kernel
theorem okRowF132X15 : holds costF132 (RowF132X15,128) = true := by decide +kernel
theorem okRowF132X16 : holds costF132 (RowF132X16,100) = true := by decide +kernel
noncomputable def pageF132 : Blocks := [(RowF132X0,128),(RowF132X1,128),(RowF132X2,128),(RowF132X3,128),(RowF132X4,128),(RowF132X5,128),(RowF132X6,128),(RowF132X7,128),(RowF132X8,128),(RowF132X9,128),(RowF132X10,128),(RowF132X11,128),(RowF132X12,128),(RowF132X13,128),(RowF132X14,128),(RowF132X15,128),(RowF132X16,100)]
theorem verifiedF132 : pageF132.all (holds costF132) = true := by
  simp only [pageF132,List.all_cons,List.all_nil,Bool.and_true,okRowF132X0,okRowF132X1,okRowF132X2,okRowF132X3,okRowF132X4,okRowF132X5,okRowF132X6,okRowF132X7,okRowF132X8,okRowF132X9,okRowF132X10,okRowF132X11,okRowF132X12,okRowF132X13,okRowF132X14,okRowF132X15,okRowF132X16]

end
end SlipF1

-- The local theorem audit includes private lemmas.
