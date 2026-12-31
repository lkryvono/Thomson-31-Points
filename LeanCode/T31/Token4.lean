module
public import T31.Issued13
public import T31.BindMat
import T31.Certificates.Stock.Stock4
import T31.Aligned4
set_option Elab.async false
set_option maxHeartbeats 0
namespace Clearing4
open G16 G16.Production
public noncomputable def paper : Issue := d
public noncomputable def prices : List Toll.Target := Keyed4.entries
public theorem valued : Issued paper := verified
public theorem lined : Toll.Target.Pass paper.a 48 prices := Keyed4.paid
public theorem size : prices.length = 10304 := Keyed4.size
end Clearing4
