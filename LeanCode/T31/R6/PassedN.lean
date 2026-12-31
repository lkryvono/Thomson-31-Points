module
import all T31.Certificates.R6.BankN
public import T31.R6.KeysN
public import T31.R6.RailsN
public import T31.R6.PointsN

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem passed : tray.Valid plan := ⟨pickupOK,lineOK,pointOK⟩
end T31.Wide.N
