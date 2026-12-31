module
public import T31.R6.KeysT0
public import T31.R6.KeysT1

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pickupOK : Walk (tray.pickup plan) 0 111 :=
  pickupChunk0 |>.join pickupChunk1
end T31.Wide.T
