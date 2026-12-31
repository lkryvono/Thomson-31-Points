module
public import T31.ExposureData

@[expose] public section
namespace T31.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_side112 : side1Ok four31 ec12 = true := by decide +kernel
theorem four_side212 : side2Ok four31 ec12 = true := by decide +kernel
theorem four_cross12 : crossOk four31 ec12 = true := by decide +kernel

end T31.Two

-- The local theorem audit includes private lemmas.
