module
public import T31.R6.PlaneE

@[expose] public section
namespace T31.Wide.E
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate6 : B.gate 2 6 114343183257927 = true := by decide +kernel
end T31.Wide.E
