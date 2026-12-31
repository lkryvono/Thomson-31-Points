module
public import T31.Certificates.MarketMap.MarketMap4
public import T31.Certificates.MarketMap.MarketMap5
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
open Markets Orbit

def catalog31 : Catalog := fun c =>
  if c.s.val.key < 1024 then hue4.palette bin4 four else hue5.palette bin5 five

end G16.Bridge
end
