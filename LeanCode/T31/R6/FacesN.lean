module
import all T31.R6.TreesN
import all T31.Certificates.R6.BankN
public import T31.R6.PayN
public import T31.R6.CoverN
public import T31.R6.PassedN
public import T31.R6.VerifiedN

@[expose] public section
namespace T31.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem continuous : Faces B.plane :=
  Forest.finish (F:=forest) (D:=plan) ⟨ready,passed,cuboidAll⟩ regionAll
    (data.validL (L:=plan.L.len) (by change 1.0623 - Face.C ≤ (2240000000:ℝ) / Face.P16.S;norm_num [Face.C,Face.P16.S]) raw basic safe) baseline
end T31.Wide.N
