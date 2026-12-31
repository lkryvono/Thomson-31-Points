module
public import T31.R6.PayT0
public import T31.R6.PayT1
public import T31.R6.PayT2

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboidAll : Walk (forest.pay plan) 0 2510 :=
  cuboidSub0 |>.join cuboidSub1 |>.join cuboidSub2
end T31.Wide.T
