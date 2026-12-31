module
public import T31.R6.CoverE0
public import T31.R6.CoverE1
public import T31.R6.CoverE2
public import T31.R6.CoverE3

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem regionAll : Walk (forest.check) 0 3375 :=
  regionSub0 |>.join regionSub1 |>.join regionSub2 |>.join regionSub3
end T31.Wide.E
