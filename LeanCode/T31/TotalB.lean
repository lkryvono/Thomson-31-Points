module
public import T31.PoolB
public import T31.RedPoint
public import T31.Certificates.SpanB.SpanB0
public import T31.Certificates.SpanB.SpanB332
public import T31.Certificates.SpanB.SpanB491
public import T31.Certificates.SpanB.SpanB628
public import T31.Certificates.SpanB.SpanB754
public import T31.Certificates.SpanB.SpanB937
public import T31.Certificates.SpanB.SpanB1106
public import T31.Certificates.SpanB.SpanB1362
public import T31.Certificates.SpanB.SpanB1636
public import T31.Certificates.SpanB.SpanB1933
public import T31.Certificates.SpanB.SpanB2198
public import T31.Certificates.SpanB.SpanB2430
public import T31.Certificates.SpanB.SpanB2611
public import T31.Certificates.SpanB.SpanB2762
public import T31.Certificates.SpanB.SpanB2968
public import T31.Certificates.SpanB.SpanB3169
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open G16 G16.Lanes G16.Speed
namespace G16.ProdB
public theorem gridPaid : Red.Patch Red.fastLookup Red.point whole 0 3375 := (Red.concat (Red.concat (Red.concat (Red.concat splice0 splice332) (Red.concat splice491 splice628)) (Red.concat (Red.concat splice754 splice937) (Red.concat splice1106 splice1362))) (Red.concat (Red.concat (Red.concat splice1636 splice1933) (Red.concat splice2198 splice2430)) (Red.concat (Red.concat splice2611 splice2762) (Red.concat splice2968 splice3169))))
public theorem full : Red.Full Red.fastLookup Red.point whole := gridPaid
end G16.ProdB
