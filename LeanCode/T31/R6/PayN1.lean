module
public import T31.R6.TreesN
import all T31.R6.TreesN

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid1152 : Walk (forest.pay plan) 1152 1169 := batch_ok (a:=1152) (n:=17) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub1 : Walk (forest.pay plan) 1152 1169 :=
  cuboid1152
end T31.Wide.N
