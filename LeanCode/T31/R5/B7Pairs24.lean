module
public import T31.Certificates.R5.B7
import all T31.Certificates.R5.B7

@[expose] public section
namespace T31.Ball.Cert.B7
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m24 : (List.range 31).all (fun j => (!( 24 < j)) || mixOk D 24 j) = true := by decide +kernel
theorem o24 : oneOk D 24 = true := by decide +kernel
theorem m25 : (List.range 31).all (fun j => (!( 25 < j)) || mixOk D 25 j) = true := by decide +kernel
theorem o25 : oneOk D 25 = true := by decide +kernel
theorem m26 : (List.range 31).all (fun j => (!( 26 < j)) || mixOk D 26 j) = true := by decide +kernel
theorem o26 : oneOk D 26 = true := by decide +kernel
end T31.Ball.Cert.B7
