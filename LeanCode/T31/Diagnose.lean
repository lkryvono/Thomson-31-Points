module
meta import T31Reader
public import T31.ExtractBad
public import T31.Output

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace T31.Search.Packed
noncomputable section
variable (t : Tables31) (s : State31) (w b x l c : Nat) (p : Move31)
theorem eightRaw (ok : (branch31 t s (args w b x l c) p).bad = 0) :
    Nat.xor (pinD t s (args w b x l c) p).q5 (ones31 w*t.d8) = 0 := by
  rw [smoothEq] at ok
  extract31 ok "LLLLLLLLLLR"
end
end T31.Search.Packed
