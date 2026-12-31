module
public import T31.Pilot.WildCheck
meta import T31Reader
set_option Elab.async false
set_option maxHeartbeats 0
namespace T31.Search.Packed.Wild.Settle.Check
loadJob "WildBank.wild"
publishPrices
@[expose] public noncomputable def master : Pilot.Offer :=
  ⟨0,0,0,22100,wildPrice,⟨0,0,115764⟩,0,0,[]⟩
end T31.Search.Packed.Wild.Settle.Check
