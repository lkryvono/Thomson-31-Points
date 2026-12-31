module
public import T31.Certificates.R6.BankT
import all T31.Certificates.R6.BankT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point4800 : Walk (tray.point plan) 4800 4896 := batch_ok (a:=4800) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4896 : Walk (tray.point plan) 4896 4992 := batch_ok (a:=4896) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4992 : Walk (tray.point plan) 4992 5088 := batch_ok (a:=4992) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5088 : Walk (tray.point plan) 5088 5132 := batch_ok (a:=5088) (n:=44) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk5 : Walk (tray.point plan) 4800 5132 :=
  point4800 |>.join point4896 |>.join point4992 |>.join point5088
end T31.Wide.T
