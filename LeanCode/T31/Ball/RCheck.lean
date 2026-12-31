module
public import T31.Certificates.Ball.RData
import all T31.Certificates.Ball.RData

@[expose] public section
namespace T31.Ball.Audit
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem okA : active.all (checkReceipt db) = true := by decide +kernel
theorem okZ : zero.all (checkReceipt db) = true := by decide +kernel
theorem ok : (active ++ zero).all (checkReceipt db) = true := by
  rw [List.all_append,okA,okZ]; rfl
end T31.Ball.Audit
