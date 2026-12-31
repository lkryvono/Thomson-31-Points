module
meta import T31Reader
public import T31.Sim

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
namespace T31.Search.Packed
noncomputable section

def pointSim (s : State31) (w b x c a m : Nat) : Sim :=
  ⟨⟨s,w,a,b,Words.chosen w x,Words.hole w c⟩,m⟩
variable (t : Tables31) (s : State31) (w b x l c : Nat) (p : Move31) (A M : Nat)

theorem varOpts : varcand t s (args w b x l c) p A M =
    (pointSim s w b x c A M).options t := by
  gate_match
end
end T31.Search.Packed
