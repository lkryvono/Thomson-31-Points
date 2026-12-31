module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pickup96 : Walk (tray.pickup plan) 96 100 := batch_ok (a:=96) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup100 : Walk (tray.pickup plan) 100 104 := batch_ok (a:=100) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup104 : Walk (tray.pickup plan) 104 108 := batch_ok (a:=104) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup108 : Walk (tray.pickup plan) 108 112 := batch_ok (a:=108) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup112 : Walk (tray.pickup plan) 112 116 := batch_ok (a:=112) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup116 : Walk (tray.pickup plan) 116 120 := batch_ok (a:=116) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup120 : Walk (tray.pickup plan) 120 124 := batch_ok (a:=120) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup124 : Walk (tray.pickup plan) 124 128 := batch_ok (a:=124) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup128 : Walk (tray.pickup plan) 128 132 := batch_ok (a:=128) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup132 : Walk (tray.pickup plan) 132 136 := batch_ok (a:=132) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup136 : Walk (tray.pickup plan) 136 140 := batch_ok (a:=136) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup140 : Walk (tray.pickup plan) 140 144 := batch_ok (a:=140) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup144 : Walk (tray.pickup plan) 144 148 := batch_ok (a:=144) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup148 : Walk (tray.pickup plan) 148 152 := batch_ok (a:=148) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup152 : Walk (tray.pickup plan) 152 156 := batch_ok (a:=152) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickupChunk1 : Walk (tray.pickup plan) 96 156 :=
  pickup96 |>.join pickup100 |>.join pickup104 |>.join pickup108 |>.join pickup112 |>.join pickup116 |>.join pickup120 |>.join pickup124 |>.join pickup128 |>.join pickup132 |>.join pickup136 |>.join pickup140 |>.join pickup144 |>.join pickup148 |>.join pickup152
end T31.Wide.E
