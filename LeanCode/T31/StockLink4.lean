module
public import T31.Certificates.Cart.Cart4
public import T31.Rails4
public import T31.Rents4
public import T31.Token4
public import T31.Sheet13H4
import all T31.Token4
import T31.Certificates.Stock.Stock4
import T31.Aligned4
import T31.Verges4
import T31.Accounted4
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid4
open G16.Toll
open Clearing4
private theorem eq_paper : paper=d := rfl
private theorem eq_prices : prices=Keyed4.entries := rfl
private theorem flatten : Keyed4.entries=trays.flat := rfl
public theorem pricesOK : prices=trays.flat := eq_prices.trans flatten
private theorem granted : Entered paper Pages4.sheet stamp axis till := by
  rw [eq_paper]
  exact ⟨rfl,rfl,total,hotOK,paidOK⟩
public theorem entered : Entered paper Pages4.sheet stamp axis till := granted
end ProofGrid4
