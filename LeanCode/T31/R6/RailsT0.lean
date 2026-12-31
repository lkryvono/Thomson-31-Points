module
public import T31.Certificates.R6.BankT
import all T31.Certificates.R6.BankT

@[expose] public section
namespace T31.Wide.T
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
theorem line72 : Walk (tray.line plan) 72 80 := batch_ok (a:=72) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line80 : Walk (tray.line plan) 80 88 := batch_ok (a:=80) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line88 : Walk (tray.line plan) 88 96 := batch_ok (a:=88) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line96 : Walk (tray.line plan) 96 104 := batch_ok (a:=96) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line104 : Walk (tray.line plan) 104 112 := batch_ok (a:=104) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line112 : Walk (tray.line plan) 112 120 := batch_ok (a:=112) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line120 : Walk (tray.line plan) 120 128 := batch_ok (a:=120) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line128 : Walk (tray.line plan) 128 136 := batch_ok (a:=128) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line136 : Walk (tray.line plan) 136 144 := batch_ok (a:=136) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line144 : Walk (tray.line plan) 144 152 := batch_ok (a:=144) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line152 : Walk (tray.line plan) 152 160 := batch_ok (a:=152) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line160 : Walk (tray.line plan) 160 168 := batch_ok (a:=160) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line168 : Walk (tray.line plan) 168 176 := batch_ok (a:=168) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line176 : Walk (tray.line plan) 176 184 := batch_ok (a:=176) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line184 : Walk (tray.line plan) 184 191 := batch_ok (a:=184) (n:=7) (f:=tray.line plan) (by decide +kernel)
theorem lineChunk0 : Walk (tray.line plan) 0 191 :=
  line0 |>.join line8 |>.join line16 |>.join line24 |>.join line32 |>.join line40 |>.join line48 |>.join line56 |>.join line64 |>.join line72 |>.join line80 |>.join line88 |>.join line96 |>.join line104 |>.join line112 |>.join line120 |>.join line128 |>.join line136 |>.join line144 |>.join line152 |>.join line160 |>.join line168 |>.join line176 |>.join line184
end T31.Wide.T
