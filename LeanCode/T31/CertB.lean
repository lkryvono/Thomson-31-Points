module
public import T31.Certificates.RailB.RailB0
public import T31.Certificates.RailB.RailB63
public import T31.Certificates.RailB.RailB126
public import T31.Certificates.RailB.RailB189
public import T31.Certificates.RailB.RailB252
public import T31.Certificates.RailB.RailB315
public import T31.Certificates.RailB.RailB378
public import T31.Certificates.RailB.RailB441
public import T31.Certificates.RailB.RailB504
public import T31.Certificates.RailB.RailB567
public import T31.Certificates.RailB.RailB630
public import T31.Certificates.RailB.RailB693
public import T31.Certificates.RailB.RailB756
public import T31.Certificates.RailB.RailB819
public import T31.Certificates.RailB.RailB882
public import T31.Certificates.RailB.RailB945
public import T31.Certificates.RailB.RailB1008
public import T31.Certificates.RailB.RailB1071
public import T31.Certificates.RailB.RailB1134
public import T31.Certificates.RailB.RailB1197
public import T31.Certificates.RailB.RailB1260
public import T31.Certificates.RailB.RailB1323
public import T31.Certificates.RailB.RailB1386
public import T31.Certificates.RailB.RailB1449
public import T31.Certificates.RailB.RailB1512
public import T31.Certificates.RailB.RailB1575
public import T31.Certificates.RailB.RailB1638
public import T31.Certificates.RailB.RailB1701
public import T31.Certificates.RailB.RailB1764
public import T31.Certificates.RailB.RailB1827
public import T31.Certificates.RailB.RailB1890

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31
namespace G16.ProdB
theorem certified : book.Certified src := by
  have h := CalB.health zone nodes
  simp only [T31.Axes.Source.health,Bool.and_eq_true] at h
  have ok : T31.Trial.Chunk validLine 0 1905 := (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid0 (T31.Trial.Chunk.merge paid63 paid126)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid189 paid252) (T31.Trial.Chunk.merge paid315 paid378))) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid441 paid504) (T31.Trial.Chunk.merge paid567 paid630)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid693 paid756) (T31.Trial.Chunk.merge paid819 paid882)))) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid945 paid1008) (T31.Trial.Chunk.merge paid1071 paid1134)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid1197 paid1260) (T31.Trial.Chunk.merge paid1323 paid1386))) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid1449 paid1512) (T31.Trial.Chunk.merge paid1575 paid1638)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid1701 paid1764) (T31.Trial.Chunk.merge paid1827 paid1890)))))
  refine ⟨h.1.1.2,ok.proof,?_,?_⟩
  · decide +kernel
  · decide +kernel
end G16.ProdB
