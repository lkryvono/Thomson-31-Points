module
public import T31.OrbitKernel

@[expose] public section

namespace T31.Orbit
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked_regular : regularTest = true := by decide +kernel

theorem checked_step : stepTest = true := by decide +kernel

theorem checked_slope : slopeTest = true := by decide +kernel

theorem checked_energy : energyTest = true := by decide +kernel

theorem checked_gram : gramTest = true := by decide +kernel
end T31.Orbit
