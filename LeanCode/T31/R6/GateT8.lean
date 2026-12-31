module
public import T31.R6.PlaneT

@[expose] public section
namespace T31.Wide.T
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate8 : B.gate 4 8 105522616091008 = true := by decide +kernel
end T31.Wide.T
