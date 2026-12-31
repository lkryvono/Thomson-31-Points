module
meta import T31Reader
public import T31.Pins
public import T31.Matrix

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace T31.Search.Packed
noncomputable section
def args (w b x l c : Nat) : Hints31 := ⟨w,ones31 w,b,x,l,c⟩
variable (t : Tables31) (s : State31) (w b x l c : Nat) (a : Move31)
theorem rev0 : (pinT t s (args w b x l c) a).q0 = revs w s 0 := by rfl
theorem rev31 : (pinT t s (args w b x l c) a).h0 = revs w s 31 := by rfl
theorem d3 : (pinD t s (args w b x l c) a).q0 = threshold (degree w s) 3 := by rfl
theorem d8 : (pinD t s (args w b x l c) a).q5 = threshold (degree w s) 8 := by rfl
theorem t31zero (ok : (branch31 t s (args w b x l c) a).bad = 0) : revs w s 31 = 0 := by
  rw [←rev31 t s w b x l c a]
  rw [smoothEq] at ok
  let L {u v : Nat} (h : Nat.lor u v = 0) := (Nat.or_eq_zero_iff.mp h).1
  let R {u v : Nat} (h : Nat.lor u v = 0) := (Nat.or_eq_zero_iff.mp h).2
  exact R (L (L (L (L (L (L (L (L (L (L (L (ok))))))))))))
end
end T31.Search.Packed
