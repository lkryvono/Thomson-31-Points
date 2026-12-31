module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point2880 : Walk (tray.point plan) 2880 2976 := batch_ok (a:=2880) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2976 : Walk (tray.point plan) 2976 3072 := batch_ok (a:=2976) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3072 : Walk (tray.point plan) 3072 3168 := batch_ok (a:=3072) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3168 : Walk (tray.point plan) 3168 3264 := batch_ok (a:=3168) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3264 : Walk (tray.point plan) 3264 3360 := batch_ok (a:=3264) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3360 : Walk (tray.point plan) 3360 3456 := batch_ok (a:=3360) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3456 : Walk (tray.point plan) 3456 3552 := batch_ok (a:=3456) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3552 : Walk (tray.point plan) 3552 3648 := batch_ok (a:=3552) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3648 : Walk (tray.point plan) 3648 3744 := batch_ok (a:=3648) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3744 : Walk (tray.point plan) 3744 3840 := batch_ok (a:=3744) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk3 : Walk (tray.point plan) 2880 3840 :=
  point2880 |>.join point2976 |>.join point3072 |>.join point3168 |>.join point3264 |>.join point3360 |>.join point3456 |>.join point3552 |>.join point3648 |>.join point3744
end T31.Wide.E
