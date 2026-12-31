module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point7680 : Walk (tray.point plan) 7680 7776 := batch_ok (a:=7680) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7776 : Walk (tray.point plan) 7776 7872 := batch_ok (a:=7776) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7872 : Walk (tray.point plan) 7872 7968 := batch_ok (a:=7872) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7968 : Walk (tray.point plan) 7968 8064 := batch_ok (a:=7968) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point8064 : Walk (tray.point plan) 8064 8160 := batch_ok (a:=8064) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point8160 : Walk (tray.point plan) 8160 8256 := batch_ok (a:=8160) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point8256 : Walk (tray.point plan) 8256 8331 := batch_ok (a:=8256) (n:=75) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk8 : Walk (tray.point plan) 7680 8331 :=
  point7680 |>.join point7776 |>.join point7872 |>.join point7968 |>.join point8064 |>.join point8160 |>.join point8256
end T31.Wide.E
