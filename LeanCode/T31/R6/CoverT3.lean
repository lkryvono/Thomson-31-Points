module
public import T31.Certificates.R6.TreesT
import all T31.Certificates.R6.TreesT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region2580 : Walk (forest.check) 2580 2772 := batch_ok (a:=2580) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2772 : Walk (forest.check) 2772 2964 := batch_ok (a:=2772) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2964 : Walk (forest.check) 2964 3156 := batch_ok (a:=2964) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3156 : Walk (forest.check) 3156 3348 := batch_ok (a:=3156) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3348 : Walk (forest.check) 3348 3375 := batch_ok (a:=3348) (n:=27) (f:=forest.check) (by decide +kernel)
theorem regionSub3 : Walk (forest.check) 2580 3375 :=
  region2580 |>.join region2772 |>.join region2964 |>.join region3156 |>.join region3348
end T31.Wide.T
