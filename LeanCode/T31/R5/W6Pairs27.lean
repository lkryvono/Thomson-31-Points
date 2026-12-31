module
public import T31.Certificates.R5.W6
import all T31.Certificates.R5.W6

@[expose] public section
namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m27 : (List.range 31).all (fun j => (!( 27 < j)) || mixOk D 27 j) = true := by decide +kernel
theorem o27 : oneOk D 27 = true := by decide +kernel
theorem m28 : (List.range 31).all (fun j => (!( 28 < j)) || mixOk D 28 j) = true := by decide +kernel
theorem o28 : oneOk D 28 = true := by decide +kernel
theorem m29 : (List.range 31).all (fun j => (!( 29 < j)) || mixOk D 29 j) = true := by decide +kernel
theorem o29 : oneOk D 29 = true := by decide +kernel
theorem m30 : (List.range 31).all (fun j => (!( 30 < j)) || mixOk D 30 j) = true := by decide +kernel
theorem o30 : oneOk D 30 = true := by decide +kernel
end T31.Ball.Cert.W6
