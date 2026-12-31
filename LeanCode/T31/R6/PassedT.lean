module
import all T31.Certificates.R6.BankT
public import T31.R6.KeysT
public import T31.R6.RailsT
public import T31.R6.PointsT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem passed : tray.Valid plan := ⟨pickupOK,lineOK,pointOK⟩
end T31.Wide.T
