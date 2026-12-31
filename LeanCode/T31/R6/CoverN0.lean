module
public import T31.R6.TreesN
import all T31.R6.TreesN

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region0 : Walk (forest.check) 0 38 := batch_ok (a:=0) (n:=38) (f:=forest.check) (by decide +kernel)
theorem region38 : Walk (forest.check) 38 133 := batch_ok (a:=38) (n:=95) (f:=forest.check) (by decide +kernel)
theorem region133 : Walk (forest.check) 133 252 := batch_ok (a:=133) (n:=119) (f:=forest.check) (by decide +kernel)
theorem region252 : Walk (forest.check) 252 263 := batch_ok (a:=252) (n:=11) (f:=forest.check) (by decide +kernel)
theorem region263 : Walk (forest.check) 263 269 := batch_ok (a:=263) (n:=6) (f:=forest.check) (by decide +kernel)
theorem region269 : Walk (forest.check) 269 358 := batch_ok (a:=269) (n:=89) (f:=forest.check) (by decide +kernel)
theorem region358 : Walk (forest.check) 358 493 := batch_ok (a:=358) (n:=135) (f:=forest.check) (by decide +kernel)
theorem region493 : Walk (forest.check) 493 610 := batch_ok (a:=493) (n:=117) (f:=forest.check) (by decide +kernel)
theorem region610 : Walk (forest.check) 610 802 := batch_ok (a:=610) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region802 : Walk (forest.check) 802 994 := batch_ok (a:=802) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region994 : Walk (forest.check) 994 1186 := batch_ok (a:=994) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1186 : Walk (forest.check) 1186 1378 := batch_ok (a:=1186) (n:=192) (f:=forest.check) (by decide +kernel)
theorem regionSub0 : Walk (forest.check) 0 1378 :=
  region0 |>.join region38 |>.join region133 |>.join region252 |>.join region263 |>.join region269 |>.join region358 |>.join region493 |>.join region610 |>.join region802 |>.join region994 |>.join region1186
end T31.Wide.N
