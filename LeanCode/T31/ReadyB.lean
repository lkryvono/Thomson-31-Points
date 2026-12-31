module
public import T31.Certificates.HalfB.HalfB1905
public import T31.Certificates.HalfB.HalfB1968
public import T31.Certificates.HalfB.HalfB2031
public import T31.Certificates.HalfB.HalfB2094

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31
namespace G16.ProdB
theorem ready : whole.Certified src := by
  have e : T31.Trial.Chunk validAny 1905 244 := (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge ext1905 ext1968) (T31.Trial.Chunk.merge ext2031 ext2094))
  have b : T31.Trial.Chunk validAny 0 2149 := T31.Trial.Chunk.merge ⟨former⟩ e
  exact ⟨certified.1,b.proof,certified.2.2⟩
end G16.ProdB
