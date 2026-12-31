module
public import T31.Certificates.R6.BankN
import all T31.Certificates.R6.BankN

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point1920 : Walk (tray.point plan) 1920 2016 := batch_ok (a:=1920) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2016 : Walk (tray.point plan) 2016 2112 := batch_ok (a:=2016) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2112 : Walk (tray.point plan) 2112 2208 := batch_ok (a:=2112) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2208 : Walk (tray.point plan) 2208 2304 := batch_ok (a:=2208) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point2304 : Walk (tray.point plan) 2304 2344 := batch_ok (a:=2304) (n:=40) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk2 : Walk (tray.point plan) 1920 2344 :=
  point1920 |>.join point2016 |>.join point2112 |>.join point2208 |>.join point2304
end T31.Wide.N
