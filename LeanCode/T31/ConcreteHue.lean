module
public import T31.HueLaw
public import T31.Ink4
public import T31.Ink5
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem fourLaws : hue4.Laws := hue4.laws (by decide +kernel)
theorem fiveLaws : hue5.Laws := hue5.laws (by decide +kernel)
end G16.Bridge
end
