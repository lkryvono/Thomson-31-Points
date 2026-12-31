module
public import T31.Certificates.R6.TreesT
import all T31.Certificates.R6.TreesT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region386 : Walk (forest.check) 386 488 := batch_ok (a:=386) (n:=102) (f:=forest.check) (by decide +kernel)
theorem region488 : Walk (forest.check) 488 492 := batch_ok (a:=488) (n:=4) (f:=forest.check) (by decide +kernel)
theorem region492 : Walk (forest.check) 492 493 := batch_ok (a:=492) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region493 : Walk (forest.check) 493 494 := batch_ok (a:=493) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region494 : Walk (forest.check) 494 503 := batch_ok (a:=494) (n:=9) (f:=forest.check) (by decide +kernel)
theorem region503 : Walk (forest.check) 503 505 := batch_ok (a:=503) (n:=2) (f:=forest.check) (by decide +kernel)
theorem region505 : Walk (forest.check) 505 508 := batch_ok (a:=505) (n:=3) (f:=forest.check) (by decide +kernel)
theorem region508 : Walk (forest.check) 508 509 := batch_ok (a:=508) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region509 : Walk (forest.check) 509 510 := batch_ok (a:=509) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region510 : Walk (forest.check) 510 535 := batch_ok (a:=510) (n:=25) (f:=forest.check) (by decide +kernel)
theorem region535 : Walk (forest.check) 535 723 := batch_ok (a:=535) (n:=188) (f:=forest.check) (by decide +kernel)
theorem region723 : Walk (forest.check) 723 729 := batch_ok (a:=723) (n:=6) (f:=forest.check) (by decide +kernel)
theorem regionSub1 : Walk (forest.check) 386 729 :=
  region386 |>.join region488 |>.join region492 |>.join region493 |>.join region494 |>.join region503 |>.join region505 |>.join region508 |>.join region509 |>.join region510 |>.join region535 |>.join region723
end T31.Wide.T
