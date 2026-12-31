module
public import T31.Certificates.R5.W6
import all T31.Certificates.R5.W6

@[expose] public section
namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m18 : (List.range 31).all (fun j => (!( 18 < j)) || mixOk D 18 j) = true := by decide +kernel
theorem o18 : oneOk D 18 = true := by decide +kernel
theorem m19 : (List.range 31).all (fun j => (!( 19 < j)) || mixOk D 19 j) = true := by decide +kernel
theorem o19 : oneOk D 19 = true := by decide +kernel
theorem m20 : (List.range 31).all (fun j => (!( 20 < j)) || mixOk D 20 j) = true := by decide +kernel
theorem o20 : oneOk D 20 = true := by decide +kernel
end T31.Ball.Cert.W6
