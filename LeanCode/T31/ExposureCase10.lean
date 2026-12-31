module
public import T31.ExposureData

@[expose] public section
namespace T31.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_side110 : side1Ok four31 ec10 = true := by decide +kernel
theorem four_side210 : side2Ok four31 ec10 = true := by decide +kernel
theorem four_cross10 : crossOk four31 ec10 = true := by decide +kernel

end T31.Two

-- The local theorem audit includes private lemmas.
