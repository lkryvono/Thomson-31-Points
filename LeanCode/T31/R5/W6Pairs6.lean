module
public import T31.Certificates.R5.W6
import all T31.Certificates.R5.W6

@[expose] public section
namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m6 : (List.range 31).all (fun j => (!( 6 < j)) || mixOk D 6 j) = true := by decide +kernel
theorem o6 : oneOk D 6 = true := by decide +kernel
theorem m7 : (List.range 31).all (fun j => (!( 7 < j)) || mixOk D 7 j) = true := by decide +kernel
theorem o7 : oneOk D 7 = true := by decide +kernel
theorem m8 : (List.range 31).all (fun j => (!( 8 < j)) || mixOk D 8 j) = true := by decide +kernel
theorem o8 : oneOk D 8 = true := by decide +kernel
end T31.Ball.Cert.W6
