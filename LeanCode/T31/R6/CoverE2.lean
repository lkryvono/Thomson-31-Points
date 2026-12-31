module
public import T31.Certificates.R6.TreesE
import all T31.Certificates.R6.TreesE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region506 : Walk (forest.check) 506 509 := batch_ok (a:=506) (n:=3) (f:=forest.check) (by decide +kernel)
theorem region509 : Walk (forest.check) 509 520 := batch_ok (a:=509) (n:=11) (f:=forest.check) (by decide +kernel)
theorem region520 : Walk (forest.check) 520 580 := batch_ok (a:=520) (n:=60) (f:=forest.check) (by decide +kernel)
theorem region580 : Walk (forest.check) 580 626 := batch_ok (a:=580) (n:=46) (f:=forest.check) (by decide +kernel)
theorem region626 : Walk (forest.check) 626 724 := batch_ok (a:=626) (n:=98) (f:=forest.check) (by decide +kernel)
theorem region724 : Walk (forest.check) 724 725 := batch_ok (a:=724) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region725 : Walk (forest.check) 725 730 := batch_ok (a:=725) (n:=5) (f:=forest.check) (by decide +kernel)
theorem region730 : Walk (forest.check) 730 739 := batch_ok (a:=730) (n:=9) (f:=forest.check) (by decide +kernel)
theorem region739 : Walk (forest.check) 739 740 := batch_ok (a:=739) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region740 : Walk (forest.check) 740 805 := batch_ok (a:=740) (n:=65) (f:=forest.check) (by decide +kernel)
theorem region805 : Walk (forest.check) 805 970 := batch_ok (a:=805) (n:=165) (f:=forest.check) (by decide +kernel)
theorem region970 : Walk (forest.check) 970 1162 := batch_ok (a:=970) (n:=192) (f:=forest.check) (by decide +kernel)
theorem regionSub2 : Walk (forest.check) 506 1162 :=
  region506 |>.join region509 |>.join region520 |>.join region580 |>.join region626 |>.join region724 |>.join region725 |>.join region730 |>.join region739 |>.join region740 |>.join region805 |>.join region970
end T31.Wide.E
