module
public import T31.R6.PayE0
public import T31.R6.PayE1
public import T31.R6.PayE2
public import T31.R6.PayE3

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboidAll : Walk (forest.pay plan) 0 4504 :=
  cuboidSub0 |>.join cuboidSub1 |>.join cuboidSub2 |>.join cuboidSub3
end T31.Wide.E
