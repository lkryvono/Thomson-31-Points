module
public import T31.Certificates.R6.TreesE
import all T31.Certificates.R6.TreesE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid2304 : Walk (forest.pay plan) 2304 2400 := batch_ok (a:=2304) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2400 : Walk (forest.pay plan) 2400 2496 := batch_ok (a:=2400) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2496 : Walk (forest.pay plan) 2496 2592 := batch_ok (a:=2496) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2592 : Walk (forest.pay plan) 2592 2688 := batch_ok (a:=2592) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2688 : Walk (forest.pay plan) 2688 2784 := batch_ok (a:=2688) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2784 : Walk (forest.pay plan) 2784 2880 := batch_ok (a:=2784) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2880 : Walk (forest.pay plan) 2880 2976 := batch_ok (a:=2880) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2976 : Walk (forest.pay plan) 2976 3072 := batch_ok (a:=2976) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3072 : Walk (forest.pay plan) 3072 3168 := batch_ok (a:=3072) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3168 : Walk (forest.pay plan) 3168 3264 := batch_ok (a:=3168) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3264 : Walk (forest.pay plan) 3264 3360 := batch_ok (a:=3264) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3360 : Walk (forest.pay plan) 3360 3456 := batch_ok (a:=3360) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub2 : Walk (forest.pay plan) 2304 3456 :=
  cuboid2304 |>.join cuboid2400 |>.join cuboid2496 |>.join cuboid2592 |>.join cuboid2688 |>.join cuboid2784 |>.join cuboid2880 |>.join cuboid2976 |>.join cuboid3072 |>.join cuboid3168 |>.join cuboid3264 |>.join cuboid3360
end T31.Wide.E
