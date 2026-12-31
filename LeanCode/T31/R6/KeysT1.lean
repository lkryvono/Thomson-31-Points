module
public import T31.Certificates.R6.BankT
import all T31.Certificates.R6.BankT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pickup96 : Walk (tray.pickup plan) 96 100 := batch_ok (a:=96) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup100 : Walk (tray.pickup plan) 100 104 := batch_ok (a:=100) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup104 : Walk (tray.pickup plan) 104 108 := batch_ok (a:=104) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup108 : Walk (tray.pickup plan) 108 111 := batch_ok (a:=108) (n:=3) (f:=tray.pickup plan) (by decide +kernel)
theorem pickupChunk1 : Walk (tray.pickup plan) 96 111 :=
  pickup96 |>.join pickup100 |>.join pickup104 |>.join pickup108
end T31.Wide.T
