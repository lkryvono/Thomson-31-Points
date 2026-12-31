module
public import T31.Certificates.R6.BankT
import all T31.Certificates.R6.BankT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point3840 : Walk (tray.point plan) 3840 3936 := batch_ok (a:=3840) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point3936 : Walk (tray.point plan) 3936 4032 := batch_ok (a:=3936) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4032 : Walk (tray.point plan) 4032 4128 := batch_ok (a:=4032) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4128 : Walk (tray.point plan) 4128 4224 := batch_ok (a:=4128) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4224 : Walk (tray.point plan) 4224 4320 := batch_ok (a:=4224) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4320 : Walk (tray.point plan) 4320 4416 := batch_ok (a:=4320) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4416 : Walk (tray.point plan) 4416 4512 := batch_ok (a:=4416) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4512 : Walk (tray.point plan) 4512 4608 := batch_ok (a:=4512) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4608 : Walk (tray.point plan) 4608 4704 := batch_ok (a:=4608) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4704 : Walk (tray.point plan) 4704 4800 := batch_ok (a:=4704) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk4 : Walk (tray.point plan) 3840 4800 :=
  point3840 |>.join point3936 |>.join point4032 |>.join point4128 |>.join point4224 |>.join point4320 |>.join point4416 |>.join point4512 |>.join point4608 |>.join point4704
end T31.Wide.T
