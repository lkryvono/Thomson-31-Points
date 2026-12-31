module
meta import T31Reader
public import T31.BindCode
public import T31.Certificates.Labeledge.Labeledge1
import all T31.Certificates.Labeledge.Labeledge1
public import T31.Certificates.LabelnearA.LabelnearA
import all T31.Certificates.LabelnearA.LabelnearA

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

loadShared "BindInputs.01.bin"
loadShared "BindInputs.02.bin"

namespace T31.Labels.Bind
theorem W_B (i : ℕ) (h : i < 8) : edge1.W i = Axes.wage X2BW i := by
  interval_cases i <;> decide +kernel
theorem W_C (i : ℕ) (h : i < 8) : nearA.W i = Axes.wage X2CW i := by
  interval_cases i <;> decide +kernel
end T31.Labels.Bind

-- The local theorem audit includes private lemmas.
