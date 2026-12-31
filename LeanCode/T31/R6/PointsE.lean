module
public import T31.R6.PointsE0
public import T31.R6.PointsE1
public import T31.R6.PointsE2
public import T31.R6.PointsE3
public import T31.R6.PointsE4
public import T31.R6.PointsE5
public import T31.R6.PointsE6
public import T31.R6.PointsE7
public import T31.R6.PointsE8

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pointOK : Walk (tray.point plan) 0 8331 :=
  pointChunk0 |>.join pointChunk1 |>.join pointChunk2 |>.join pointChunk3 |>.join pointChunk4 |>.join pointChunk5 |>.join pointChunk6 |>.join pointChunk7 |>.join pointChunk8
end T31.Wide.E
