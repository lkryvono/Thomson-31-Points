module
public import T31.Certificates.R6.BankN
import all T31.Certificates.R6.BankN

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pickup0 : Walk (tray.pickup plan) 0 4 := batch_ok (a:=0) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup4 : Walk (tray.pickup plan) 4 8 := batch_ok (a:=4) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup8 : Walk (tray.pickup plan) 8 12 := batch_ok (a:=8) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup12 : Walk (tray.pickup plan) 12 16 := batch_ok (a:=12) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup16 : Walk (tray.pickup plan) 16 20 := batch_ok (a:=16) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup20 : Walk (tray.pickup plan) 20 24 := batch_ok (a:=20) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup24 : Walk (tray.pickup plan) 24 28 := batch_ok (a:=24) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup28 : Walk (tray.pickup plan) 28 32 := batch_ok (a:=28) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup32 : Walk (tray.pickup plan) 32 36 := batch_ok (a:=32) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup36 : Walk (tray.pickup plan) 36 40 := batch_ok (a:=36) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup40 : Walk (tray.pickup plan) 40 44 := batch_ok (a:=40) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup44 : Walk (tray.pickup plan) 44 48 := batch_ok (a:=44) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup48 : Walk (tray.pickup plan) 48 50 := batch_ok (a:=48) (n:=2) (f:=tray.pickup plan) (by decide +kernel)
theorem pickupChunk0 : Walk (tray.pickup plan) 0 50 :=
  pickup0 |>.join pickup4 |>.join pickup8 |>.join pickup12 |>.join pickup16 |>.join pickup20 |>.join pickup24 |>.join pickup28 |>.join pickup32 |>.join pickup36 |>.join pickup40 |>.join pickup44 |>.join pickup48
end T31.Wide.N
