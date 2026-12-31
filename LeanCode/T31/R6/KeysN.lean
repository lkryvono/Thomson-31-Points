module
public import T31.R6.KeysN0

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pickupOK : Walk (tray.pickup plan) 0 50 :=
  pickupChunk0
end T31.Wide.N
