module
public import T31.Certificates.R5.A
import all T31.Certificates.R5.A

@[expose] public section
namespace T31.Ball.Cert.A
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m17 : (List.range 31).all (fun j => (!( 17 < j)) || mixOk D 17 j) = true := by decide +kernel
theorem o17 : oneOk D 17 = true := by decide +kernel
theorem m18 : (List.range 31).all (fun j => (!( 18 < j)) || mixOk D 18 j) = true := by decide +kernel
theorem o18 : oneOk D 18 = true := by decide +kernel
theorem m19 : (List.range 31).all (fun j => (!( 19 < j)) || mixOk D 19 j) = true := by decide +kernel
theorem o19 : oneOk D 19 = true := by decide +kernel
end T31.Ball.Cert.A
