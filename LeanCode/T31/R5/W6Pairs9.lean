module
public import T31.Certificates.R5.W6
import all T31.Certificates.R5.W6

@[expose] public section
namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m9 : (List.range 31).all (fun j => (!( 9 < j)) || mixOk D 9 j) = true := by decide +kernel
theorem o9 : oneOk D 9 = true := by decide +kernel
theorem m10 : (List.range 31).all (fun j => (!( 10 < j)) || mixOk D 10 j) = true := by decide +kernel
theorem o10 : oneOk D 10 = true := by decide +kernel
theorem m11 : (List.range 31).all (fun j => (!( 11 < j)) || mixOk D 11 j) = true := by decide +kernel
theorem o11 : oneOk D 11 = true := by decide +kernel
end T31.Ball.Cert.W6
