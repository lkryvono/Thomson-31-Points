module
public import T31.PoolA
public import T31.RedPoint
public import T31.Certificates.SpanA.SpanA0
public import T31.Certificates.SpanA.SpanA360
public import T31.Certificates.SpanA.SpanA709
public import T31.Certificates.SpanA.SpanA963
public import T31.Certificates.SpanA.SpanA1294
public import T31.Certificates.SpanA.SpanA1654
public import T31.Certificates.SpanA.SpanA2014
public import T31.Certificates.SpanA.SpanA2299
public import T31.Certificates.SpanA.SpanA2652
public import T31.Certificates.SpanA.SpanA2992
public import T31.Certificates.SpanA.SpanA3342
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open G16 G16.Lanes G16.Speed
namespace G16.ProdA
public theorem gridPaid : Red.Patch Red.fastLookup Red.point whole 0 3375 := (Red.concat (Red.concat (Red.concat splice0 splice360) (Red.concat splice709 (Red.concat splice963 splice1294))) (Red.concat (Red.concat splice1654 (Red.concat splice2014 splice2299)) (Red.concat splice2652 (Red.concat splice2992 splice3342))))
public theorem full : Red.Full Red.fastLookup Red.point whole := gridPaid
end G16.ProdA
