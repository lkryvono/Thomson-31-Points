module
public import T31.Issued13
public import T31.BindMat
import T31.Certificates.Stock.Stock5
import T31.Aligned5
set_option Elab.async false
set_option maxHeartbeats 0
namespace Clearing5
open G16 G16.Production
public noncomputable def paper : Issue := d
public noncomputable def prices : List Toll.Target := Keyed5.entries
public theorem valued : Issued paper := verified
public theorem lined : Toll.Target.Pass paper.a 32 prices := Keyed5.paid
public theorem size : prices.length = 13498 := Keyed5.size
end Clearing5
