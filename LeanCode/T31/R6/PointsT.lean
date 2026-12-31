module
public import T31.R6.PointsT0
public import T31.R6.PointsT1
public import T31.R6.PointsT2
public import T31.R6.PointsT3
public import T31.R6.PointsT4
public import T31.R6.PointsT5

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pointOK : Walk (tray.point plan) 0 5132 :=
  pointChunk0 |>.join pointChunk1 |>.join pointChunk2 |>.join pointChunk3 |>.join pointChunk4 |>.join pointChunk5
end T31.Wide.T
