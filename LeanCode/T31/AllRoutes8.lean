module
public import T31.Certificates.BatchGraph.BatchGraph000
public import T31.Certificates.BatchGraph.BatchGraph064
public import T31.Certificates.BatchGraph.BatchGraph128
public import T31.Certificates.BatchGraph.BatchGraph192
public import T31.Certificates.BatchGraph.BatchGraph256
public import T31.Certificates.BatchGraph.BatchGraph320
public import T31.Certificates.BatchGraph.BatchGraph384
public import T31.Certificates.BatchGraph.BatchGraph448
public import T31.Certificates.BatchGraph.BatchGraph512
public import T31.Certificates.BatchGraph.BatchGraph576
public import T31.Certificates.BatchGraph.BatchGraph640
public import T31.Certificates.BatchGraph.BatchGraph704
public import T31.Certificates.BatchGraph.BatchGraph768
public import T31.Certificates.BatchGraph.BatchGraph832

/-!
# The 835 triangulations with their boxes

`roster8` lists the triangulations that the search leaves, each with its boxes of edge lengths. `routes8`
says that the boxes of a triangulation cover all edge lengths that a minimizer can have.
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace T31.NetPaid
open Cert
@[expose] public noncomputable def roster8 : List Entry := (((BatchGraph000All ++ (BatchGraph064All ++ BatchGraph128All)) ++ ((BatchGraph192All ++ BatchGraph256All) ++ (BatchGraph320All ++ BatchGraph384All))) ++ ((BatchGraph448All ++ (BatchGraph512All ++ BatchGraph576All)) ++ ((BatchGraph640All ++ BatchGraph704All) ++ (BatchGraph768All ++ BatchGraph832All))))
public theorem routes8 : Covers roster8 := (together (together (together BatchGraph000OK (together BatchGraph064OK BatchGraph128OK)) (together (together BatchGraph192OK BatchGraph256OK) (together BatchGraph320OK BatchGraph384OK))) (together (together BatchGraph448OK (together BatchGraph512OK BatchGraph576OK)) (together (together BatchGraph640OK BatchGraph704OK) (together BatchGraph768OK BatchGraph832OK))))
end T31.NetPaid
