module
public import T31.R6.PlaneN

@[expose] public section
namespace T31.Wide.N
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate4 : B.gate 0 4 123166199427388 = true := by decide +kernel
end T31.Wide.N
