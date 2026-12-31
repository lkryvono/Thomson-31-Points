module
meta import T31Reader
public import T31.RootWords

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

def fanStart (n : Nat) (d : Data31) : Run31 :=
  ⟨fan31 n d.root, root31 0, d.tree, 0⟩
def fanEnd (n : Nat) (t : Tables31) (b : Size31) (d : Data31) :=
  runFrom t (fanStart n d) b.levels
end
end T31.Search.Packed
