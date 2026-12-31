module
public import T31.PoolC
public import T31.RedPoint
public import T31.Certificates.SpanC.SpanC0
public import T31.Certificates.SpanC.SpanC279
public import T31.Certificates.SpanC.SpanC438
public import T31.Certificates.SpanC.SpanC587
public import T31.Certificates.SpanC.SpanC713
public import T31.Certificates.SpanC.SpanC829
public import T31.Certificates.SpanC.SpanC965
public import T31.Certificates.SpanC.SpanC1172
public import T31.Certificates.SpanC.SpanC1412
public import T31.Certificates.SpanC.SpanC1710
public import T31.Certificates.SpanC.SpanC2017
public import T31.Certificates.SpanC.SpanC2267
public import T31.Certificates.SpanC.SpanC2491
public import T31.Certificates.SpanC.SpanC2658
public import T31.Certificates.SpanC.SpanC2797
public import T31.Certificates.SpanC.SpanC2970
public import T31.Certificates.SpanC.SpanC3182
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open G16 G16.Lanes G16.Speed
namespace G16.ProdC
public theorem gridPaid : Red.Patch Red.fastLookup Red.point whole 0 3375 := (Red.concat (Red.concat (Red.concat (Red.concat splice0 splice279) (Red.concat splice438 splice587)) (Red.concat (Red.concat splice713 splice829) (Red.concat splice965 splice1172))) (Red.concat (Red.concat (Red.concat splice1412 splice1710) (Red.concat splice2017 splice2267)) (Red.concat (Red.concat splice2491 splice2658) (Red.concat splice2797 (Red.concat splice2970 splice3182)))))
public theorem full : Red.Full Red.fastLookup Red.point whole := gridPaid
end G16.ProdC
