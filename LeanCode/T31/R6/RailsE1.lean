module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem line192 : Walk (tray.line plan) 192 200 := batch_ok (a:=192) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line200 : Walk (tray.line plan) 200 208 := batch_ok (a:=200) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line208 : Walk (tray.line plan) 208 216 := batch_ok (a:=208) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line216 : Walk (tray.line plan) 216 224 := batch_ok (a:=216) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line224 : Walk (tray.line plan) 224 232 := batch_ok (a:=224) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line232 : Walk (tray.line plan) 232 240 := batch_ok (a:=232) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line240 : Walk (tray.line plan) 240 248 := batch_ok (a:=240) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line248 : Walk (tray.line plan) 248 256 := batch_ok (a:=248) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line256 : Walk (tray.line plan) 256 264 := batch_ok (a:=256) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line264 : Walk (tray.line plan) 264 272 := batch_ok (a:=264) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line272 : Walk (tray.line plan) 272 277 := batch_ok (a:=272) (n:=5) (f:=tray.line plan) (by decide +kernel)
theorem lineChunk1 : Walk (tray.line plan) 192 277 :=
  line192 |>.join line200 |>.join line208 |>.join line216 |>.join line224 |>.join line232 |>.join line240 |>.join line248 |>.join line256 |>.join line264 |>.join line272
end T31.Wide.E
