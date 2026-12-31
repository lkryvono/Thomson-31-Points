module
public import T31.Certificates.R6.TreesE
import all T31.Certificates.R6.TreesE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid3456 : Walk (forest.pay plan) 3456 3552 := batch_ok (a:=3456) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3552 : Walk (forest.pay plan) 3552 3648 := batch_ok (a:=3552) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3648 : Walk (forest.pay plan) 3648 3744 := batch_ok (a:=3648) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3744 : Walk (forest.pay plan) 3744 3840 := batch_ok (a:=3744) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3840 : Walk (forest.pay plan) 3840 3936 := batch_ok (a:=3840) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3936 : Walk (forest.pay plan) 3936 4032 := batch_ok (a:=3936) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid4032 : Walk (forest.pay plan) 4032 4128 := batch_ok (a:=4032) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid4128 : Walk (forest.pay plan) 4128 4224 := batch_ok (a:=4128) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid4224 : Walk (forest.pay plan) 4224 4320 := batch_ok (a:=4224) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid4320 : Walk (forest.pay plan) 4320 4416 := batch_ok (a:=4320) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid4416 : Walk (forest.pay plan) 4416 4504 := batch_ok (a:=4416) (n:=88) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub3 : Walk (forest.pay plan) 3456 4504 :=
  cuboid3456 |>.join cuboid3552 |>.join cuboid3648 |>.join cuboid3744 |>.join cuboid3840 |>.join cuboid3936 |>.join cuboid4032 |>.join cuboid4128 |>.join cuboid4224 |>.join cuboid4320 |>.join cuboid4416
end T31.Wide.E
