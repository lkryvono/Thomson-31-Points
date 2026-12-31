module
public import T31.Certificates.R5.A
import all T31.Certificates.R5.A

@[expose] public section
namespace T31.Ball.Cert.A
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m14 : (List.range 31).all (fun j => (!( 14 < j)) || mixOk D 14 j) = true := by decide +kernel
theorem o14 : oneOk D 14 = true := by decide +kernel
theorem m15 : (List.range 31).all (fun j => (!( 15 < j)) || mixOk D 15 j) = true := by decide +kernel
theorem o15 : oneOk D 15 = true := by decide +kernel
theorem m16 : (List.range 31).all (fun j => (!( 16 < j)) || mixOk D 16 j) = true := by decide +kernel
theorem o16 : oneOk D 16 = true := by decide +kernel
end T31.Ball.Cert.A
