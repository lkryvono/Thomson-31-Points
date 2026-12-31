module
import all T31.Certificates.R6.TreesE
import all T31.Certificates.R6.BankE
public import T31.R6.PayE
public import T31.R6.CoverE
public import T31.R6.PassedE
public import T31.R6.VerifiedE

@[expose] public section
namespace T31.Wide.E
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem continuous : Faces B.plane :=
  Forest.finish (F:=forest) (D:=plan) ⟨ready,passed,cuboidAll⟩ regionAll
    (data.validL (L:=plan.L.len) (by change 1.0623 - Face.C ≤ (2240000000:ℝ) / Face.P16.S;norm_num [Face.C,Face.P16.S]) raw basic safe) baseline
end T31.Wide.E
