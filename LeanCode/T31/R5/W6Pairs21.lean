module
public import T31.Certificates.R5.W6
import all T31.Certificates.R5.W6

@[expose] public section
namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m21 : (List.range 31).all (fun j => (!( 21 < j)) || mixOk D 21 j) = true := by decide +kernel
theorem o21 : oneOk D 21 = true := by decide +kernel
theorem m22 : (List.range 31).all (fun j => (!( 22 < j)) || mixOk D 22 j) = true := by decide +kernel
theorem o22 : oneOk D 22 = true := by decide +kernel
theorem m23 : (List.range 31).all (fun j => (!( 23 < j)) || mixOk D 23 j) = true := by decide +kernel
theorem o23 : oneOk D 23 = true := by decide +kernel
end T31.Ball.Cert.W6
