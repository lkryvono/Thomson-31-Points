module
public import T31.R6.RailsE0
public import T31.R6.RailsE1

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem lineOK : Walk (tray.line plan) 0 277 :=
  lineChunk0 |>.join lineChunk1
end T31.Wide.E
