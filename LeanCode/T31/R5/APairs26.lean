module
public import T31.Certificates.R5.A
import all T31.Certificates.R5.A

@[expose] public section
namespace T31.Ball.Cert.A
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m26 : (List.range 31).all (fun j => (!( 26 < j)) || mixOk D 26 j) = true := by decide +kernel
theorem o26 : oneOk D 26 = true := by decide +kernel
theorem m27 : (List.range 31).all (fun j => (!( 27 < j)) || mixOk D 27 j) = true := by decide +kernel
theorem o27 : oneOk D 27 = true := by decide +kernel
theorem m28 : (List.range 31).all (fun j => (!( 28 < j)) || mixOk D 28 j) = true := by decide +kernel
theorem o28 : oneOk D 28 = true := by decide +kernel
end T31.Ball.Cert.A
