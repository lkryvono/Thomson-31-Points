module
public import T31.Certificates.R6.TreesE
import all T31.Certificates.R6.TreesE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region1162 : Walk (forest.check) 1162 1354 := batch_ok (a:=1162) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1354 : Walk (forest.check) 1354 1546 := batch_ok (a:=1354) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1546 : Walk (forest.check) 1546 1738 := batch_ok (a:=1546) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1738 : Walk (forest.check) 1738 1930 := batch_ok (a:=1738) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1930 : Walk (forest.check) 1930 2122 := batch_ok (a:=1930) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2122 : Walk (forest.check) 2122 2314 := batch_ok (a:=2122) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2314 : Walk (forest.check) 2314 2506 := batch_ok (a:=2314) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2506 : Walk (forest.check) 2506 2698 := batch_ok (a:=2506) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2698 : Walk (forest.check) 2698 2890 := batch_ok (a:=2698) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2890 : Walk (forest.check) 2890 3082 := batch_ok (a:=2890) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3082 : Walk (forest.check) 3082 3274 := batch_ok (a:=3082) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3274 : Walk (forest.check) 3274 3375 := batch_ok (a:=3274) (n:=101) (f:=forest.check) (by decide +kernel)
theorem regionSub3 : Walk (forest.check) 1162 3375 :=
  region1162 |>.join region1354 |>.join region1546 |>.join region1738 |>.join region1930 |>.join region2122 |>.join region2314 |>.join region2506 |>.join region2698 |>.join region2890 |>.join region3082 |>.join region3274
end T31.Wide.E
