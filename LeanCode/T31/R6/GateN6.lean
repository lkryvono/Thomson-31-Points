module
public import T31.R6.PlaneN

@[expose] public section
namespace T31.Wide.N
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate6 : B.gate 2 6 114342217598812 = true := by decide +kernel
end T31.Wide.N
