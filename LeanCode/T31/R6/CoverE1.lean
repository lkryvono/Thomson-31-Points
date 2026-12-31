module
public import T31.Certificates.R6.TreesE
import all T31.Certificates.R6.TreesE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region282 : Walk (forest.check) 282 305 := batch_ok (a:=282) (n:=23) (f:=forest.check) (by decide +kernel)
theorem region305 : Walk (forest.check) 305 401 := batch_ok (a:=305) (n:=96) (f:=forest.check) (by decide +kernel)
theorem region401 : Walk (forest.check) 401 488 := batch_ok (a:=401) (n:=87) (f:=forest.check) (by decide +kernel)
theorem region488 : Walk (forest.check) 488 489 := batch_ok (a:=488) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region489 : Walk (forest.check) 489 490 := batch_ok (a:=489) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region490 : Walk (forest.check) 490 491 := batch_ok (a:=490) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region491 : Walk (forest.check) 491 492 := batch_ok (a:=491) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region492 : Walk (forest.check) 492 493 := batch_ok (a:=492) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region493 : Walk (forest.check) 493 494 := batch_ok (a:=493) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region494 : Walk (forest.check) 494 504 := batch_ok (a:=494) (n:=10) (f:=forest.check) (by decide +kernel)
theorem region504 : Walk (forest.check) 504 505 := batch_ok (a:=504) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region505 : Walk (forest.check) 505 506 := batch_ok (a:=505) (n:=1) (f:=forest.check) (by decide +kernel)
theorem regionSub1 : Walk (forest.check) 282 506 :=
  region282 |>.join region305 |>.join region401 |>.join region488 |>.join region489 |>.join region490 |>.join region491 |>.join region492 |>.join region493 |>.join region494 |>.join region504 |>.join region505
end T31.Wide.E
