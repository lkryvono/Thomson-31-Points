module
public import T31.Certificates.RailA.RailA0
public import T31.Certificates.RailA.RailA63
public import T31.Certificates.RailA.RailA126
public import T31.Certificates.RailA.RailA189
public import T31.Certificates.RailA.RailA252
public import T31.Certificates.RailA.RailA315
public import T31.Certificates.RailA.RailA378
public import T31.Certificates.RailA.RailA441
public import T31.Certificates.RailA.RailA504
public import T31.Certificates.RailA.RailA567
public import T31.Certificates.RailA.RailA630
public import T31.Certificates.RailA.RailA693
public import T31.Certificates.RailA.RailA756
public import T31.Certificates.RailA.RailA819
public import T31.Certificates.RailA.RailA882
public import T31.Certificates.RailA.RailA945
public import T31.Certificates.RailA.RailA1008
public import T31.Certificates.RailA.RailA1071
public import T31.Certificates.RailA.RailA1134
public import T31.Certificates.RailA.RailA1197
public import T31.Certificates.RailA.RailA1260
public import T31.Certificates.RailA.RailA1323
public import T31.Certificates.RailA.RailA1386
public import T31.Certificates.RailA.RailA1449
public import T31.Certificates.RailA.RailA1512
public import T31.Certificates.RailA.RailA1575
public import T31.Certificates.RailA.RailA1638
public import T31.Certificates.RailA.RailA1701
public import T31.Certificates.RailA.RailA1764
public import T31.Certificates.RailA.RailA1827
public import T31.Certificates.RailA.RailA1890

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31
namespace G16.ProdA
theorem certified : book.Certified src := by
  have h := CalA.health zone nodes
  simp only [T31.Axes.Source.health,Bool.and_eq_true] at h
  have ok : T31.Trial.Chunk validLine 0 1905 := (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid0 (T31.Trial.Chunk.merge paid63 paid126)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid189 paid252) (T31.Trial.Chunk.merge paid315 paid378))) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid441 paid504) (T31.Trial.Chunk.merge paid567 paid630)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid693 paid756) (T31.Trial.Chunk.merge paid819 paid882)))) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid945 paid1008) (T31.Trial.Chunk.merge paid1071 paid1134)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid1197 paid1260) (T31.Trial.Chunk.merge paid1323 paid1386))) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid1449 paid1512) (T31.Trial.Chunk.merge paid1575 paid1638)) (T31.Trial.Chunk.merge (T31.Trial.Chunk.merge paid1701 paid1764) (T31.Trial.Chunk.merge paid1827 paid1890)))))
  refine ⟨h.1.1.2,ok.proof,?_,?_⟩
  · decide +kernel
  · decide +kernel
end G16.ProdA
