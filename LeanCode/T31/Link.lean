module
meta import T31Reader
public import T31.Inline

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section
theorem postLink (t : Tables31) (s : State31) (h : Hints31) (p : Move31) :
    smooth31 t s h p = varPost t s h p (endPlain t s h p) (nat_lit 4294967295) := by
  inline_gate
end
end T31.Search.Packed
