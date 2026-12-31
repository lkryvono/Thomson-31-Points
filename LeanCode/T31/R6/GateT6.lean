module
public import T31.R6.PlaneT

@[expose] public section
namespace T31.Wide.T
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate6 : B.gate 2 6 114343312726118 = true := by decide +kernel
end T31.Wide.T
