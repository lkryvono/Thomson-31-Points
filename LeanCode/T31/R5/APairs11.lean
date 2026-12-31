module
public import T31.Certificates.R5.A
import all T31.Certificates.R5.A

@[expose] public section
namespace T31.Ball.Cert.A
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m11 : (List.range 31).all (fun j => (!( 11 < j)) || mixOk D 11 j) = true := by decide +kernel
theorem o11 : oneOk D 11 = true := by decide +kernel
theorem m12 : (List.range 31).all (fun j => (!( 12 < j)) || mixOk D 12 j) = true := by decide +kernel
theorem o12 : oneOk D 12 = true := by decide +kernel
theorem m13 : (List.range 31).all (fun j => (!( 13 < j)) || mixOk D 13 j) = true := by decide +kernel
theorem o13 : oneOk D 13 = true := by decide +kernel
end T31.Ball.Cert.A
