module
public import T31.R6.TreesN
import all T31.R6.TreesN

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region1378 : Walk (forest.check) 1378 1570 := batch_ok (a:=1378) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1570 : Walk (forest.check) 1570 1762 := batch_ok (a:=1570) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1762 : Walk (forest.check) 1762 1954 := batch_ok (a:=1762) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1954 : Walk (forest.check) 1954 2146 := batch_ok (a:=1954) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2146 : Walk (forest.check) 2146 2338 := batch_ok (a:=2146) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2338 : Walk (forest.check) 2338 2530 := batch_ok (a:=2338) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2530 : Walk (forest.check) 2530 2722 := batch_ok (a:=2530) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2722 : Walk (forest.check) 2722 2914 := batch_ok (a:=2722) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2914 : Walk (forest.check) 2914 3106 := batch_ok (a:=2914) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3106 : Walk (forest.check) 3106 3298 := batch_ok (a:=3106) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3298 : Walk (forest.check) 3298 3375 := batch_ok (a:=3298) (n:=77) (f:=forest.check) (by decide +kernel)
theorem regionSub1 : Walk (forest.check) 1378 3375 :=
  region1378 |>.join region1570 |>.join region1762 |>.join region1954 |>.join region2146 |>.join region2338 |>.join region2530 |>.join region2722 |>.join region2914 |>.join region3106 |>.join region3298
end T31.Wide.N
