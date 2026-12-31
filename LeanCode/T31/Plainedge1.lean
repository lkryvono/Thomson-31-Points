module
public import T31.Plain
public import T31.Certificates.Labeledge.Labeledge1
import all T31.Certificates.Labeledge.Labeledge1
@[expose] public section
namespace T31.Labels
set_option maxHeartbeats 0
set_option maxRecDepth 22000
def edge1Plain : Plain.Table where
  base := -49442276176
  W i := (24135914435286873595256909790477585318228285073099139231460285220988093325904125754804590510206 >>> (40*i))%1099511627776
  B := ⟨1760290792,1285099480,2114754816,2482054384⟩
  price := Plain.read edge1Block
end T31.Labels
