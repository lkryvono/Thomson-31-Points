module
public import T31.Plain
public import T31.Certificates.LabelnearA.LabelnearA
import all T31.Certificates.LabelnearA.LabelnearA
@[expose] public section
namespace T31.Labels
set_option maxHeartbeats 0
set_option maxRecDepth 22000
def nearAPlain : Plain.Table where
  base := -49887692685
  W i := (24289686723647509543230604611386555396177280328691420840739356254126102922950025929249660704654 >>> (40*i))%1099511627776
  B := ⟨1379703424,1985362192,2893669944,3722678664⟩
  price := Plain.read nearABlock
end T31.Labels
