module
public import T31.R6.HarmE
public import T31.R6.PlaneE
public import T31.R6.OuterBound

@[expose] public section
namespace T31.Wide.E
open Rims Outer
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem raw : verify data.h data.raw = true := by decide +kernel
theorem basic : data.correct = true := by decide +kernel
theorem safe : Outer.safe data = true := by decide +kernel
theorem valid : data.p.Valid := data.valid raw basic safe
theorem baseline : (B.plane.base:ℝ) ≤ Face.P16.S * data.p.base :=
  data.base (by decide +kernel) (by decide +kernel)
end T31.Wide.E
