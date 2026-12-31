module
public import T31.SliceGate
public import T31.Token5
import all T31.Token5
import T31.Certificates.Stock.Stock5
import T31.Slices5
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
open G16 G16.Zone
namespace ProofGrid5
open Clearing5
private theorem initShift : Approaches paper := legalShift
public theorem proposed : Approaches paper := initShift
end ProofGrid5
