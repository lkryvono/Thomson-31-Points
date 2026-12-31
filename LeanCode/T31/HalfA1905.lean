module
public import T31.HalfA

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace G16.ProdA
private theorem extra1905 : T31.Trial.All (validAny) 1905 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1908 : T31.Trial.All (validAny) 1908 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1911 : T31.Trial.All (validAny) 1911 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1914 : T31.Trial.All (validAny) 1914 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1917 : T31.Trial.All (validAny) 1917 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1920 : T31.Trial.All (validAny) 1920 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1923 : T31.Trial.All (validAny) 1923 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1926 : T31.Trial.All (validAny) 1926 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1929 : T31.Trial.All (validAny) 1929 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1932 : T31.Trial.All (validAny) 1932 3 := by unfold T31.Trial.All; decide +kernel
private theorem extra1935 : T31.Trial.All (validAny) 1935 2 := by unfold T31.Trial.All; decide +kernel
theorem ext1905 : T31.Trial.Chunk validAny 1905 32 := (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.mk extra1905) (T31.Trial.Chunk.mk extra1908)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.mk extra1911) (T31.Trial.Chunk.merge (T31.Trial.Chunk.mk extra1914) (T31.Trial.Chunk.mk extra1917)))) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.mk extra1920) (T31.Trial.Chunk.merge (T31.Trial.Chunk.mk extra1923) (T31.Trial.Chunk.mk extra1926))) (T31.Trial.Chunk.merge (T31.Trial.Chunk.mk extra1929) (T31.Trial.Chunk.merge (T31.Trial.Chunk.mk extra1932) (T31.Trial.Chunk.mk extra1935)))))
end G16.ProdA
