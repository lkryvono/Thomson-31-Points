module
public import T31.Certificates.R5.W6
import all T31.Certificates.R5.W6

@[expose] public section
namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m3 : (List.range 31).all (fun j => (!( 3 < j)) || mixOk D 3 j) = true := by decide +kernel
theorem o3 : oneOk D 3 = true := by decide +kernel
theorem m4 : (List.range 31).all (fun j => (!( 4 < j)) || mixOk D 4 j) = true := by decide +kernel
theorem o4 : oneOk D 4 = true := by decide +kernel
theorem m5 : (List.range 31).all (fun j => (!( 5 < j)) || mixOk D 5 j) = true := by decide +kernel
theorem o5 : oneOk D 5 = true := by decide +kernel
end T31.Ball.Cert.W6
