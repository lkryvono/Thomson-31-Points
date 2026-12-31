module
import all T31.Certificates.R6.BankE
public import T31.R6.KeysE
public import T31.R6.RailsE
public import T31.R6.PointsE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem passed : tray.Valid plan := ⟨pickupOK,lineOK,pointOK⟩
end T31.Wide.E
