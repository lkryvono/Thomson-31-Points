module
public import T31.Certificates.R5.W6
import all T31.Certificates.R5.W6

@[expose] public section
namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m15 : (List.range 31).all (fun j => (!( 15 < j)) || mixOk D 15 j) = true := by decide +kernel
theorem o15 : oneOk D 15 = true := by decide +kernel
theorem m16 : (List.range 31).all (fun j => (!( 16 < j)) || mixOk D 16 j) = true := by decide +kernel
theorem o16 : oneOk D 16 = true := by decide +kernel
theorem m17 : (List.range 31).all (fun j => (!( 17 < j)) || mixOk D 17 j) = true := by decide +kernel
theorem o17 : oneOk D 17 = true := by decide +kernel
end T31.Ball.Cert.W6
