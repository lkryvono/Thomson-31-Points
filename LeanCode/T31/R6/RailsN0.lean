module
public import T31.Certificates.R6.BankN
import all T31.Certificates.R6.BankN

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem line0 : Walk (tray.line plan) 0 8 := batch_ok (a:=0) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line8 : Walk (tray.line plan) 8 16 := batch_ok (a:=8) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line16 : Walk (tray.line plan) 16 24 := batch_ok (a:=16) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line24 : Walk (tray.line plan) 24 32 := batch_ok (a:=24) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line32 : Walk (tray.line plan) 32 40 := batch_ok (a:=32) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line40 : Walk (tray.line plan) 40 48 := batch_ok (a:=40) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line48 : Walk (tray.line plan) 48 56 := batch_ok (a:=48) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line56 : Walk (tray.line plan) 56 64 := batch_ok (a:=56) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line64 : Walk (tray.line plan) 64 72 := batch_ok (a:=64) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line72 : Walk (tray.line plan) 72 73 := batch_ok (a:=72) (n:=1) (f:=tray.line plan) (by decide +kernel)
theorem lineChunk0 : Walk (tray.line plan) 0 73 :=
  line0 |>.join line8 |>.join line16 |>.join line24 |>.join line32 |>.join line40 |>.join line48 |>.join line56 |>.join line64 |>.join line72
end T31.Wide.N
