module
public import T31.Certificates.R6.TreesT
import all T31.Certificates.R6.TreesT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid2304 : Walk (forest.pay plan) 2304 2400 := batch_ok (a:=2304) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2400 : Walk (forest.pay plan) 2400 2496 := batch_ok (a:=2400) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid2496 : Walk (forest.pay plan) 2496 2510 := batch_ok (a:=2496) (n:=14) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub2 : Walk (forest.pay plan) 2304 2510 :=
  cuboid2304 |>.join cuboid2400 |>.join cuboid2496
end T31.Wide.T
