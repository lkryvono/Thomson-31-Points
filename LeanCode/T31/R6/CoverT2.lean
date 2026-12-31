module
public import T31.Certificates.R6.TreesT
import all T31.Certificates.R6.TreesT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region729 : Walk (forest.check) 729 734 := batch_ok (a:=729) (n:=5) (f:=forest.check) (by decide +kernel)
theorem region734 : Walk (forest.check) 734 744 := batch_ok (a:=734) (n:=10) (f:=forest.check) (by decide +kernel)
theorem region744 : Walk (forest.check) 744 852 := batch_ok (a:=744) (n:=108) (f:=forest.check) (by decide +kernel)
theorem region852 : Walk (forest.check) 852 1044 := batch_ok (a:=852) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1044 : Walk (forest.check) 1044 1236 := batch_ok (a:=1044) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1236 : Walk (forest.check) 1236 1428 := batch_ok (a:=1236) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1428 : Walk (forest.check) 1428 1620 := batch_ok (a:=1428) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1620 : Walk (forest.check) 1620 1812 := batch_ok (a:=1620) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1812 : Walk (forest.check) 1812 2004 := batch_ok (a:=1812) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2004 : Walk (forest.check) 2004 2196 := batch_ok (a:=2004) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2196 : Walk (forest.check) 2196 2388 := batch_ok (a:=2196) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2388 : Walk (forest.check) 2388 2580 := batch_ok (a:=2388) (n:=192) (f:=forest.check) (by decide +kernel)
theorem regionSub2 : Walk (forest.check) 729 2580 :=
  region729 |>.join region734 |>.join region744 |>.join region852 |>.join region1044 |>.join region1236 |>.join region1428 |>.join region1620 |>.join region1812 |>.join region2004 |>.join region2196 |>.join region2388
end T31.Wide.T
