module
import all T31.Fold31
public import T31.SlipList
meta import T31Reader

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open T31 Speed
namespace SlipF0
noncomputable section
loadWage31 "SlipF0.bin"
noncomputable def signed (a i : ℕ) := (Speed.field a 48 i : ℤ)-4398046511104
open T31.Slip Ledger15
noncomputable def loF129 := signed FloorsF129
theorem totalF129 : 0 ≤ bill 129 loF129 + 10*(87315290:ℤ) := by decide +kernel
noncomputable def costF129 := folded Fold31.tags Fold31.q loF129
theorem okRowF129X0 : holds costF129 (RowF129X0,128) = true := by decide +kernel
theorem okRowF129X1 : holds costF129 (RowF129X1,128) = true := by decide +kernel
theorem okRowF129X2 : holds costF129 (RowF129X2,128) = true := by decide +kernel
theorem okRowF129X3 : holds costF129 (RowF129X3,128) = true := by decide +kernel
theorem okRowF129X4 : holds costF129 (RowF129X4,128) = true := by decide +kernel
theorem okRowF129X5 : holds costF129 (RowF129X5,128) = true := by decide +kernel
theorem okRowF129X6 : holds costF129 (RowF129X6,128) = true := by decide +kernel
theorem okRowF129X7 : holds costF129 (RowF129X7,128) = true := by decide +kernel
theorem okRowF129X8 : holds costF129 (RowF129X8,128) = true := by decide +kernel
theorem okRowF129X9 : holds costF129 (RowF129X9,128) = true := by decide +kernel
theorem okRowF129X10 : holds costF129 (RowF129X10,128) = true := by decide +kernel
theorem okRowF129X11 : holds costF129 (RowF129X11,32) = true := by decide +kernel
noncomputable def pageF129 : Blocks := [(RowF129X0,128),(RowF129X1,128),(RowF129X2,128),(RowF129X3,128),(RowF129X4,128),(RowF129X5,128),(RowF129X6,128),(RowF129X7,128),(RowF129X8,128),(RowF129X9,128),(RowF129X10,128),(RowF129X11,32)]
theorem verifiedF129 : pageF129.all (holds costF129) = true := by
  simp only [pageF129,List.all_cons,List.all_nil,Bool.and_true,okRowF129X0,okRowF129X1,okRowF129X2,okRowF129X3,okRowF129X4,okRowF129X5,okRowF129X6,okRowF129X7,okRowF129X8,okRowF129X9,okRowF129X10,okRowF129X11]
noncomputable def loF161 := signed FloorsF161
theorem totalF161 : 0 ≤ bill 161 loF161 + 10*(94238808:ℤ) := by decide +kernel
noncomputable def costF161 := folded Fold31.tags Fold31.q loF161
theorem okRowF161X0 : holds costF161 (RowF161X0,128) = true := by decide +kernel
theorem okRowF161X1 : holds costF161 (RowF161X1,128) = true := by decide +kernel
theorem okRowF161X2 : holds costF161 (RowF161X2,128) = true := by decide +kernel
theorem okRowF161X3 : holds costF161 (RowF161X3,128) = true := by decide +kernel
theorem okRowF161X4 : holds costF161 (RowF161X4,128) = true := by decide +kernel
theorem okRowF161X5 : holds costF161 (RowF161X5,128) = true := by decide +kernel
theorem okRowF161X6 : holds costF161 (RowF161X6,128) = true := by decide +kernel
theorem okRowF161X7 : holds costF161 (RowF161X7,128) = true := by decide +kernel
theorem okRowF161X8 : holds costF161 (RowF161X8,128) = true := by decide +kernel
theorem okRowF161X9 : holds costF161 (RowF161X9,128) = true := by decide +kernel
theorem okRowF161X10 : holds costF161 (RowF161X10,128) = true := by decide +kernel
theorem okRowF161X11 : holds costF161 (RowF161X11,128) = true := by decide +kernel
theorem okRowF161X12 : holds costF161 (RowF161X12,8) = true := by decide +kernel
noncomputable def pageF161 : Blocks := [(RowF161X0,128),(RowF161X1,128),(RowF161X2,128),(RowF161X3,128),(RowF161X4,128),(RowF161X5,128),(RowF161X6,128),(RowF161X7,128),(RowF161X8,128),(RowF161X9,128),(RowF161X10,128),(RowF161X11,128),(RowF161X12,8)]
theorem verifiedF161 : pageF161.all (holds costF161) = true := by
  simp only [pageF161,List.all_cons,List.all_nil,Bool.and_true,okRowF161X0,okRowF161X1,okRowF161X2,okRowF161X3,okRowF161X4,okRowF161X5,okRowF161X6,okRowF161X7,okRowF161X8,okRowF161X9,okRowF161X10,okRowF161X11,okRowF161X12]
noncomputable def loF98 := signed FloorsF98
theorem totalF98 : 0 ≤ bill 98 loF98 + 10*(104837759:ℤ) := by decide +kernel
noncomputable def costF98 := folded Fold31.tags Fold31.q loF98
theorem okRowF98X0 : holds costF98 (RowF98X0,128) = true := by decide +kernel
theorem okRowF98X1 : holds costF98 (RowF98X1,128) = true := by decide +kernel
theorem okRowF98X2 : holds costF98 (RowF98X2,128) = true := by decide +kernel
theorem okRowF98X3 : holds costF98 (RowF98X3,128) = true := by decide +kernel
theorem okRowF98X4 : holds costF98 (RowF98X4,128) = true := by decide +kernel
theorem okRowF98X5 : holds costF98 (RowF98X5,128) = true := by decide +kernel
theorem okRowF98X6 : holds costF98 (RowF98X6,128) = true := by decide +kernel
theorem okRowF98X7 : holds costF98 (RowF98X7,128) = true := by decide +kernel
theorem okRowF98X8 : holds costF98 (RowF98X8,128) = true := by decide +kernel
theorem okRowF98X9 : holds costF98 (RowF98X9,128) = true := by decide +kernel
theorem okRowF98X10 : holds costF98 (RowF98X10,128) = true := by decide +kernel
theorem okRowF98X11 : holds costF98 (RowF98X11,128) = true := by decide +kernel
theorem okRowF98X12 : holds costF98 (RowF98X12,128) = true := by decide +kernel
theorem okRowF98X13 : holds costF98 (RowF98X13,46) = true := by decide +kernel
noncomputable def pageF98 : Blocks := [(RowF98X0,128),(RowF98X1,128),(RowF98X2,128),(RowF98X3,128),(RowF98X4,128),(RowF98X5,128),(RowF98X6,128),(RowF98X7,128),(RowF98X8,128),(RowF98X9,128),(RowF98X10,128),(RowF98X11,128),(RowF98X12,128),(RowF98X13,46)]
theorem verifiedF98 : pageF98.all (holds costF98) = true := by
  simp only [pageF98,List.all_cons,List.all_nil,Bool.and_true,okRowF98X0,okRowF98X1,okRowF98X2,okRowF98X3,okRowF98X4,okRowF98X5,okRowF98X6,okRowF98X7,okRowF98X8,okRowF98X9,okRowF98X10,okRowF98X11,okRowF98X12,okRowF98X13]
noncomputable def loF130 := signed FloorsF130
theorem totalF130 : 0 ≤ bill 130 loF130 + 10*(91527089:ℤ) := by decide +kernel
noncomputable def costF130 := folded Fold31.tags Fold31.q loF130
theorem okRowF130X0 : holds costF130 (RowF130X0,128) = true := by decide +kernel
theorem okRowF130X1 : holds costF130 (RowF130X1,128) = true := by decide +kernel
theorem okRowF130X2 : holds costF130 (RowF130X2,128) = true := by decide +kernel
theorem okRowF130X3 : holds costF130 (RowF130X3,128) = true := by decide +kernel
theorem okRowF130X4 : holds costF130 (RowF130X4,128) = true := by decide +kernel
theorem okRowF130X5 : holds costF130 (RowF130X5,128) = true := by decide +kernel
theorem okRowF130X6 : holds costF130 (RowF130X6,128) = true := by decide +kernel
theorem okRowF130X7 : holds costF130 (RowF130X7,128) = true := by decide +kernel
theorem okRowF130X8 : holds costF130 (RowF130X8,128) = true := by decide +kernel
theorem okRowF130X9 : holds costF130 (RowF130X9,128) = true := by decide +kernel
theorem okRowF130X10 : holds costF130 (RowF130X10,128) = true := by decide +kernel
theorem okRowF130X11 : holds costF130 (RowF130X11,128) = true := by decide +kernel
theorem okRowF130X12 : holds costF130 (RowF130X12,128) = true := by decide +kernel
theorem okRowF130X13 : holds costF130 (RowF130X13,128) = true := by decide +kernel
theorem okRowF130X14 : holds costF130 (RowF130X14,128) = true := by decide +kernel
theorem okRowF130X15 : holds costF130 (RowF130X15,128) = true := by decide +kernel
theorem okRowF130X16 : holds costF130 (RowF130X16,9) = true := by decide +kernel
noncomputable def pageF130 : Blocks := [(RowF130X0,128),(RowF130X1,128),(RowF130X2,128),(RowF130X3,128),(RowF130X4,128),(RowF130X5,128),(RowF130X6,128),(RowF130X7,128),(RowF130X8,128),(RowF130X9,128),(RowF130X10,128),(RowF130X11,128),(RowF130X12,128),(RowF130X13,128),(RowF130X14,128),(RowF130X15,128),(RowF130X16,9)]
theorem verifiedF130 : pageF130.all (holds costF130) = true := by
  simp only [pageF130,List.all_cons,List.all_nil,Bool.and_true,okRowF130X0,okRowF130X1,okRowF130X2,okRowF130X3,okRowF130X4,okRowF130X5,okRowF130X6,okRowF130X7,okRowF130X8,okRowF130X9,okRowF130X10,okRowF130X11,okRowF130X12,okRowF130X13,okRowF130X14,okRowF130X15,okRowF130X16]
noncomputable def loF162 := signed FloorsF162
theorem totalF162 : 0 ≤ bill 162 loF162 + 10*(98323796:ℤ) := by decide +kernel
noncomputable def costF162 := folded Fold31.tags Fold31.q loF162
theorem okRowF162X0 : holds costF162 (RowF162X0,128) = true := by decide +kernel
theorem okRowF162X1 : holds costF162 (RowF162X1,128) = true := by decide +kernel
theorem okRowF162X2 : holds costF162 (RowF162X2,128) = true := by decide +kernel
theorem okRowF162X3 : holds costF162 (RowF162X3,128) = true := by decide +kernel
theorem okRowF162X4 : holds costF162 (RowF162X4,128) = true := by decide +kernel
theorem okRowF162X5 : holds costF162 (RowF162X5,128) = true := by decide +kernel
theorem okRowF162X6 : holds costF162 (RowF162X6,128) = true := by decide +kernel
theorem okRowF162X7 : holds costF162 (RowF162X7,128) = true := by decide +kernel
theorem okRowF162X8 : holds costF162 (RowF162X8,128) = true := by decide +kernel
theorem okRowF162X9 : holds costF162 (RowF162X9,128) = true := by decide +kernel
theorem okRowF162X10 : holds costF162 (RowF162X10,128) = true := by decide +kernel
theorem okRowF162X11 : holds costF162 (RowF162X11,128) = true := by decide +kernel
theorem okRowF162X12 : holds costF162 (RowF162X12,128) = true := by decide +kernel
theorem okRowF162X13 : holds costF162 (RowF162X13,128) = true := by decide +kernel
theorem okRowF162X14 : holds costF162 (RowF162X14,128) = true := by decide +kernel
theorem okRowF162X15 : holds costF162 (RowF162X15,128) = true := by decide +kernel
theorem okRowF162X16 : holds costF162 (RowF162X16,128) = true := by decide +kernel
theorem okRowF162X17 : holds costF162 (RowF162X17,5) = true := by decide +kernel
noncomputable def pageF162 : Blocks := [(RowF162X0,128),(RowF162X1,128),(RowF162X2,128),(RowF162X3,128),(RowF162X4,128),(RowF162X5,128),(RowF162X6,128),(RowF162X7,128),(RowF162X8,128),(RowF162X9,128),(RowF162X10,128),(RowF162X11,128),(RowF162X12,128),(RowF162X13,128),(RowF162X14,128),(RowF162X15,128),(RowF162X16,128),(RowF162X17,5)]
theorem verifiedF162 : pageF162.all (holds costF162) = true := by
  simp only [pageF162,List.all_cons,List.all_nil,Bool.and_true,okRowF162X0,okRowF162X1,okRowF162X2,okRowF162X3,okRowF162X4,okRowF162X5,okRowF162X6,okRowF162X7,okRowF162X8,okRowF162X9,okRowF162X10,okRowF162X11,okRowF162X12,okRowF162X13,okRowF162X14,okRowF162X15,okRowF162X16,okRowF162X17]
noncomputable def loF99 := signed FloorsF99
theorem totalF99 : 0 ≤ bill 99 loF99 + 10*(109049558:ℤ) := by decide +kernel
noncomputable def costF99 := folded Fold31.tags Fold31.q loF99
theorem okRowF99X0 : holds costF99 (RowF99X0,128) = true := by decide +kernel
theorem okRowF99X1 : holds costF99 (RowF99X1,128) = true := by decide +kernel
theorem okRowF99X2 : holds costF99 (RowF99X2,128) = true := by decide +kernel
theorem okRowF99X3 : holds costF99 (RowF99X3,128) = true := by decide +kernel
theorem okRowF99X4 : holds costF99 (RowF99X4,128) = true := by decide +kernel
theorem okRowF99X5 : holds costF99 (RowF99X5,128) = true := by decide +kernel
theorem okRowF99X6 : holds costF99 (RowF99X6,128) = true := by decide +kernel
theorem okRowF99X7 : holds costF99 (RowF99X7,128) = true := by decide +kernel
theorem okRowF99X8 : holds costF99 (RowF99X8,128) = true := by decide +kernel
theorem okRowF99X9 : holds costF99 (RowF99X9,128) = true := by decide +kernel
theorem okRowF99X10 : holds costF99 (RowF99X10,128) = true := by decide +kernel
theorem okRowF99X11 : holds costF99 (RowF99X11,128) = true := by decide +kernel
theorem okRowF99X12 : holds costF99 (RowF99X12,128) = true := by decide +kernel
theorem okRowF99X13 : holds costF99 (RowF99X13,128) = true := by decide +kernel
theorem okRowF99X14 : holds costF99 (RowF99X14,1) = true := by decide +kernel
noncomputable def pageF99 : Blocks := [(RowF99X0,128),(RowF99X1,128),(RowF99X2,128),(RowF99X3,128),(RowF99X4,128),(RowF99X5,128),(RowF99X6,128),(RowF99X7,128),(RowF99X8,128),(RowF99X9,128),(RowF99X10,128),(RowF99X11,128),(RowF99X12,128),(RowF99X13,128),(RowF99X14,1)]
theorem verifiedF99 : pageF99.all (holds costF99) = true := by
  simp only [pageF99,List.all_cons,List.all_nil,Bool.and_true,okRowF99X0,okRowF99X1,okRowF99X2,okRowF99X3,okRowF99X4,okRowF99X5,okRowF99X6,okRowF99X7,okRowF99X8,okRowF99X9,okRowF99X10,okRowF99X11,okRowF99X12,okRowF99X13,okRowF99X14]

end
end SlipF0

-- The local theorem audit includes private lemmas.
