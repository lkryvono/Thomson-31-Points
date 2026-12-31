module
public import T31.R6.PlaneE

@[expose] public section
namespace T31.Wide.E
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem gate8 : B.gate 4 8 105521918527384 = true := by decide +kernel
end T31.Wide.E
