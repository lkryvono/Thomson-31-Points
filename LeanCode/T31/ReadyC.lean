module
public import T31.Certificates.HalfC.HalfC1905
public import T31.Certificates.HalfC.HalfC1968
public import T31.Certificates.HalfC.HalfC2031
public import T31.Certificates.HalfC.HalfC2094
public import T31.Certificates.HalfC.HalfC2157

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31
namespace G16.ProdC
theorem ready : whole.Certified src := by
  have e : T31.Trial.Chunk validAny 1905 276 := (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge ext1905 ext1968) (T31.Trial.Chunk.merge ext2031 (T31.Trial.Chunk.merge ext2094 ext2157)))
  have b : T31.Trial.Chunk validAny 0 2181 := T31.Trial.Chunk.merge ⟨former⟩ e
  exact ⟨certified.1,b.proof,certified.2.2⟩
end G16.ProdC
