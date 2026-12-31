module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point0 : Walk (tray.point plan) 0 96 := batch_ok (a:=0) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point96 : Walk (tray.point plan) 96 192 := batch_ok (a:=96) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point192 : Walk (tray.point plan) 192 288 := batch_ok (a:=192) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point288 : Walk (tray.point plan) 288 384 := batch_ok (a:=288) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point384 : Walk (tray.point plan) 384 480 := batch_ok (a:=384) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point480 : Walk (tray.point plan) 480 576 := batch_ok (a:=480) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point576 : Walk (tray.point plan) 576 672 := batch_ok (a:=576) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point672 : Walk (tray.point plan) 672 768 := batch_ok (a:=672) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point768 : Walk (tray.point plan) 768 864 := batch_ok (a:=768) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point864 : Walk (tray.point plan) 864 960 := batch_ok (a:=864) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk0 : Walk (tray.point plan) 0 960 :=
  point0 |>.join point96 |>.join point192 |>.join point288 |>.join point384 |>.join point480 |>.join point576 |>.join point672 |>.join point768 |>.join point864
end T31.Wide.E
