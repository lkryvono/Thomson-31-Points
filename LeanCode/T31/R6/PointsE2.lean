module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point1920 : Walk (tray.point plan) 1920 2016 := batch_ok (a:=1920) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2016 : Walk (tray.point plan) 2016 2112 := batch_ok (a:=2016) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2112 : Walk (tray.point plan) 2112 2208 := batch_ok (a:=2112) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2208 : Walk (tray.point plan) 2208 2304 := batch_ok (a:=2208) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2304 : Walk (tray.point plan) 2304 2400 := batch_ok (a:=2304) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2400 : Walk (tray.point plan) 2400 2496 := batch_ok (a:=2400) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2496 : Walk (tray.point plan) 2496 2592 := batch_ok (a:=2496) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2592 : Walk (tray.point plan) 2592 2688 := batch_ok (a:=2592) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2688 : Walk (tray.point plan) 2688 2784 := batch_ok (a:=2688) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2784 : Walk (tray.point plan) 2784 2880 := batch_ok (a:=2784) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk2 : Walk (tray.point plan) 1920 2880 :=
  point1920 |>.join point2016 |>.join point2112 |>.join point2208 |>.join point2304 |>.join point2400 |>.join point2496 |>.join point2592 |>.join point2688 |>.join point2784
end T31.Wide.E
