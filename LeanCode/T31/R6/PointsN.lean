module
public import T31.R6.PointsN0
public import T31.R6.PointsN1
public import T31.R6.PointsN2

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pointOK : Walk (tray.point plan) 0 2344 :=
  pointChunk0 |>.join pointChunk1 |>.join pointChunk2
end T31.Wide.N
