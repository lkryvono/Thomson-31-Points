module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point5760 : Walk (tray.point plan) 5760 5856 := batch_ok (a:=5760) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5856 : Walk (tray.point plan) 5856 5952 := batch_ok (a:=5856) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point5952 : Walk (tray.point plan) 5952 6048 := batch_ok (a:=5952) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6048 : Walk (tray.point plan) 6048 6144 := batch_ok (a:=6048) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6144 : Walk (tray.point plan) 6144 6240 := batch_ok (a:=6144) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6240 : Walk (tray.point plan) 6240 6336 := batch_ok (a:=6240) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6336 : Walk (tray.point plan) 6336 6432 := batch_ok (a:=6336) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6432 : Walk (tray.point plan) 6432 6528 := batch_ok (a:=6432) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6528 : Walk (tray.point plan) 6528 6624 := batch_ok (a:=6528) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6624 : Walk (tray.point plan) 6624 6720 := batch_ok (a:=6624) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk6 : Walk (tray.point plan) 5760 6720 :=
  point5760 |>.join point5856 |>.join point5952 |>.join point6048 |>.join point6144 |>.join point6240 |>.join point6336 |>.join point6432 |>.join point6528 |>.join point6624
end T31.Wide.E
