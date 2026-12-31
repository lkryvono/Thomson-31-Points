module
public import T31.Certificates.R5.B7
import all T31.Certificates.R5.B7

@[expose] public section
namespace T31.Ball.Cert.B7
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m0 : (List.range 31).all (fun j => (!( 0 < j)) || mixOk D 0 j) = true := by decide +kernel
theorem o0 : oneOk D 0 = true := by decide +kernel
theorem m1 : (List.range 31).all (fun j => (!( 1 < j)) || mixOk D 1 j) = true := by decide +kernel
theorem o1 : oneOk D 1 = true := by decide +kernel
theorem m2 : (List.range 31).all (fun j => (!( 2 < j)) || mixOk D 2 j) = true := by decide +kernel
theorem o2 : oneOk D 2 = true := by decide +kernel
end T31.Ball.Cert.B7
