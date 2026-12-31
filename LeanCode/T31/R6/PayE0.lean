module
public import T31.Certificates.R6.TreesE
import all T31.Certificates.R6.TreesE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid0 : Walk (forest.pay plan) 0 96 := batch_ok (a:=0) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid96 : Walk (forest.pay plan) 96 192 := batch_ok (a:=96) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid192 : Walk (forest.pay plan) 192 288 := batch_ok (a:=192) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid288 : Walk (forest.pay plan) 288 384 := batch_ok (a:=288) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid384 : Walk (forest.pay plan) 384 480 := batch_ok (a:=384) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid480 : Walk (forest.pay plan) 480 576 := batch_ok (a:=480) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid576 : Walk (forest.pay plan) 576 672 := batch_ok (a:=576) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid672 : Walk (forest.pay plan) 672 768 := batch_ok (a:=672) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid768 : Walk (forest.pay plan) 768 864 := batch_ok (a:=768) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid864 : Walk (forest.pay plan) 864 960 := batch_ok (a:=864) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid960 : Walk (forest.pay plan) 960 1056 := batch_ok (a:=960) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1056 : Walk (forest.pay plan) 1056 1152 := batch_ok (a:=1056) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub0 : Walk (forest.pay plan) 0 1152 :=
  cuboid0 |>.join cuboid96 |>.join cuboid192 |>.join cuboid288 |>.join cuboid384 |>.join cuboid480 |>.join cuboid576 |>.join cuboid672 |>.join cuboid768 |>.join cuboid864 |>.join cuboid960 |>.join cuboid1056
end T31.Wide.E
