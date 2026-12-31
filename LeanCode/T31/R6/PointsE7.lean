module
public import T31.Certificates.R6.BankE
import all T31.Certificates.R6.BankE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point6720 : Walk (tray.point plan) 6720 6816 := batch_ok (a:=6720) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6816 : Walk (tray.point plan) 6816 6912 := batch_ok (a:=6816) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6912 : Walk (tray.point plan) 6912 7008 := batch_ok (a:=6912) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7008 : Walk (tray.point plan) 7008 7104 := batch_ok (a:=7008) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7104 : Walk (tray.point plan) 7104 7200 := batch_ok (a:=7104) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7200 : Walk (tray.point plan) 7200 7296 := batch_ok (a:=7200) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7296 : Walk (tray.point plan) 7296 7392 := batch_ok (a:=7296) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7392 : Walk (tray.point plan) 7392 7488 := batch_ok (a:=7392) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7488 : Walk (tray.point plan) 7488 7584 := batch_ok (a:=7488) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7584 : Walk (tray.point plan) 7584 7680 := batch_ok (a:=7584) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk7 : Walk (tray.point plan) 6720 7680 :=
  point6720 |>.join point6816 |>.join point6912 |>.join point7008 |>.join point7104 |>.join point7200 |>.join point7296 |>.join point7392 |>.join point7488 |>.join point7584
end T31.Wide.E
