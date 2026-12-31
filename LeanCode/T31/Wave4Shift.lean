module
public import T31.SliceGate
public import T31.Token4
import all T31.Token4
import T31.Certificates.Stock.Stock4
import T31.Slices4
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid4
open Clearing4
private theorem initShift : Approaches paper := legalShift
public theorem proposed : Approaches paper := initShift
end ProofGrid4
