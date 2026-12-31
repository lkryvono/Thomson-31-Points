module
public import T31.HalfA1905

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31
namespace G16.ProdA
theorem ready : whole.Certified src := by
  have e : T31.Trial.Chunk validAny 1905 32 := ext1905
  have b : T31.Trial.Chunk validAny 0 1937 := T31.Trial.Chunk.merge ⟨former⟩ e
  exact ⟨certified.1,b.proof,certified.2.2⟩
end G16.ProdA
