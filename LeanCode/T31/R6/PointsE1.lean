module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point960 : Walk (tray.point plan) 960 1056 := batch_ok (a:=960) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1056 : Walk (tray.point plan) 1056 1152 := batch_ok (a:=1056) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1152 : Walk (tray.point plan) 1152 1248 := batch_ok (a:=1152) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1248 : Walk (tray.point plan) 1248 1344 := batch_ok (a:=1248) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1344 : Walk (tray.point plan) 1344 1440 := batch_ok (a:=1344) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1440 : Walk (tray.point plan) 1440 1536 := batch_ok (a:=1440) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1536 : Walk (tray.point plan) 1536 1632 := batch_ok (a:=1536) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1632 : Walk (tray.point plan) 1632 1728 := batch_ok (a:=1632) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1728 : Walk (tray.point plan) 1728 1824 := batch_ok (a:=1728) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point1824 : Walk (tray.point plan) 1824 1920 := batch_ok (a:=1824) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk1 : Walk (tray.point plan) 960 1920 :=
  point960 |>.join point1056 |>.join point1152 |>.join point1248 |>.join point1344 |>.join point1440 |>.join point1536 |>.join point1632 |>.join point1728 |>.join point1824
end T31.Wide.E
