module
public import T31.Wrap8
import T31.Certificates.BillBatch.BillBatch000
import T31.Certificates.BillBatch.BillBatch064
import T31.Certificates.BillBatch.BillBatch128
import T31.Certificates.BillBatch.BillBatch192
import T31.Certificates.BillBatch.BillBatch256
import T31.Certificates.BillBatch.BillBatch320
import T31.Certificates.BillBatch.BillBatch384
import T31.Certificates.BillBatch.BillBatch448
import T31.Certificates.BillBatch.BillBatch512
import T31.Certificates.BillBatch.BillBatch576
import T31.Certificates.BillBatch.BillBatch640
import T31.Certificates.BillBatch.BillBatch704
import T31.Certificates.BillBatch.BillBatch768
import T31.Certificates.BillBatch.BillBatch832

/-!
# All boxes of edge lengths

`paid` says that none of the 2,903 boxes in the list `roster8` contains a minimizer other than the
configuration of the theorem. The boxes belong to the 835 triangulations that the search leaves. The
modules `BillBatch…` join the checks of the single boxes, which are the modules `Box…`.
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open T31.NetPaid T31.Assembly.Production
namespace T31.Settlement8
public theorem paid : Group8 roster8 := (both8 (both8 (both8 BillBatch000OK (both8 BillBatch064OK BillBatch128OK)) (both8 (both8 BillBatch192OK BillBatch256OK) (both8 BillBatch320OK BillBatch384OK))) (both8 (both8 BillBatch448OK (both8 BillBatch512OK BillBatch576OK)) (both8 (both8 BillBatch640OK BillBatch704OK) (both8 BillBatch768OK BillBatch832OK))))
end T31.Settlement8
