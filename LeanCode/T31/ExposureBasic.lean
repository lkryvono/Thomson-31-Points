module
public import T31.ExposureData

@[expose] public section
namespace T31.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem four_base : baseOk four31 = true := by decide +kernel
theorem four_free : freeOk four31 = true := by decide +kernel
theorem four_pair : pairOk four31 = true := by decide +kernel
theorem four_total : totalOk four31 = true := by decide +kernel

end T31.Two

-- The local theorem audit includes private lemmas.
