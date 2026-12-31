module
public import T31.Certificates.R6.TreesE
import all T31.Certificates.R6.TreesE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region0 : Walk (forest.check) 0 27 := batch_ok (a:=0) (n:=27) (f:=forest.check) (by decide +kernel)
theorem region27 : Walk (forest.check) 27 38 := batch_ok (a:=27) (n:=11) (f:=forest.check) (by decide +kernel)
theorem region38 : Walk (forest.check) 38 56 := batch_ok (a:=38) (n:=18) (f:=forest.check) (by decide +kernel)
theorem region56 : Walk (forest.check) 56 247 := batch_ok (a:=56) (n:=191) (f:=forest.check) (by decide +kernel)
theorem region247 : Walk (forest.check) 247 252 := batch_ok (a:=247) (n:=5) (f:=forest.check) (by decide +kernel)
theorem region252 : Walk (forest.check) 252 253 := batch_ok (a:=252) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region253 : Walk (forest.check) 253 264 := batch_ok (a:=253) (n:=11) (f:=forest.check) (by decide +kernel)
theorem region264 : Walk (forest.check) 264 266 := batch_ok (a:=264) (n:=2) (f:=forest.check) (by decide +kernel)
theorem region266 : Walk (forest.check) 266 267 := batch_ok (a:=266) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region267 : Walk (forest.check) 267 268 := batch_ok (a:=267) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region268 : Walk (forest.check) 268 269 := batch_ok (a:=268) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region269 : Walk (forest.check) 269 282 := batch_ok (a:=269) (n:=13) (f:=forest.check) (by decide +kernel)
theorem regionSub0 : Walk (forest.check) 0 282 :=
  region0 |>.join region27 |>.join region38 |>.join region56 |>.join region247 |>.join region252 |>.join region253 |>.join region264 |>.join region266 |>.join region267 |>.join region268 |>.join region269
end T31.Wide.E
