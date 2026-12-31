module
public import T31.Certificates.R5.A
import all T31.Certificates.R5.A

@[expose] public section
namespace T31.Ball.Cert.A
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m8 : (List.range 31).all (fun j => (!( 8 < j)) || mixOk D 8 j) = true := by decide +kernel
theorem o8 : oneOk D 8 = true := by decide +kernel
theorem m9 : (List.range 31).all (fun j => (!( 9 < j)) || mixOk D 9 j) = true := by decide +kernel
theorem o9 : oneOk D 9 = true := by decide +kernel
theorem m10 : (List.range 31).all (fun j => (!( 10 < j)) || mixOk D 10 j) = true := by decide +kernel
theorem o10 : oneOk D 10 = true := by decide +kernel
end T31.Ball.Cert.A
