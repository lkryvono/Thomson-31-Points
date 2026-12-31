module
public import T31.Certificates.Cart.Cart5
public import T31.Rails5
public import T31.Rents5
public import T31.Token5
public import T31.Sheet13H5
import all T31.Token5
import T31.Certificates.Stock.Stock5
import T31.Aligned5
import T31.Verges5
import T31.Accounted5
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid5
open G16.Toll
open Clearing5
private theorem eq_paper : paper=d := rfl
private theorem eq_prices : prices=Keyed5.entries := rfl
private theorem flatten : Keyed5.entries=trays.flat := rfl
public theorem pricesOK : prices=trays.flat := eq_prices.trans flatten
private theorem granted : Entered paper Pages5.sheet stamp axis till := by
  rw [eq_paper]
  exact ⟨rfl,rfl,total,hotOK,paidOK⟩
public theorem entered : Entered paper Pages5.sheet stamp axis till := granted
end ProofGrid5
