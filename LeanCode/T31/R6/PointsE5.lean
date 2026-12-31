module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point4800 : Walk (tray.point plan) 4800 4896 := batch_ok (a:=4800) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4896 : Walk (tray.point plan) 4896 4992 := batch_ok (a:=4896) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point4992 : Walk (tray.point plan) 4992 5088 := batch_ok (a:=4992) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5088 : Walk (tray.point plan) 5088 5184 := batch_ok (a:=5088) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5184 : Walk (tray.point plan) 5184 5280 := batch_ok (a:=5184) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5280 : Walk (tray.point plan) 5280 5376 := batch_ok (a:=5280) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5376 : Walk (tray.point plan) 5376 5472 := batch_ok (a:=5376) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5472 : Walk (tray.point plan) 5472 5568 := batch_ok (a:=5472) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5568 : Walk (tray.point plan) 5568 5664 := batch_ok (a:=5568) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5664 : Walk (tray.point plan) 5664 5760 := batch_ok (a:=5664) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk5 : Walk (tray.point plan) 4800 5760 :=
  point4800 |>.join point4896 |>.join point4992 |>.join point5088 |>.join point5184 |>.join point5280 |>.join point5376 |>.join point5472 |>.join point5568 |>.join point5664
end T31.Wide.E
