module
public import T31.Certificates.R6.TreesT
import all T31.Certificates.R6.TreesT

@[expose] public section
namespace T31.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region0 : Walk (forest.check) 0 42 := batch_ok (a:=0) (n:=42) (f:=forest.check) (by decide +kernel)
theorem region42 : Walk (forest.check) 42 84 := batch_ok (a:=42) (n:=42) (f:=forest.check) (by decide +kernel)
theorem region84 : Walk (forest.check) 84 252 := batch_ok (a:=84) (n:=168) (f:=forest.check) (by decide +kernel)
theorem region252 : Walk (forest.check) 252 253 := batch_ok (a:=252) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region253 : Walk (forest.check) 253 265 := batch_ok (a:=253) (n:=12) (f:=forest.check) (by decide +kernel)
theorem region265 : Walk (forest.check) 265 267 := batch_ok (a:=265) (n:=2) (f:=forest.check) (by decide +kernel)
theorem region267 : Walk (forest.check) 267 268 := batch_ok (a:=267) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region268 : Walk (forest.check) 268 269 := batch_ok (a:=268) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region269 : Walk (forest.check) 269 283 := batch_ok (a:=269) (n:=14) (f:=forest.check) (by decide +kernel)
theorem region283 : Walk (forest.check) 283 284 := batch_ok (a:=283) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region284 : Walk (forest.check) 284 299 := batch_ok (a:=284) (n:=15) (f:=forest.check) (by decide +kernel)
theorem region299 : Walk (forest.check) 299 386 := batch_ok (a:=299) (n:=87) (f:=forest.check) (by decide +kernel)
theorem regionSub0 : Walk (forest.check) 0 386 :=
  region0 |>.join region42 |>.join region84 |>.join region252 |>.join region253 |>.join region265 |>.join region267 |>.join region268 |>.join region269 |>.join region283 |>.join region284 |>.join region299
end T31.Wide.T
