module
public import T31.Certificates.R5.A
import all T31.Certificates.R5.A

@[expose] public section
namespace T31.Ball.Cert.A
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem m0 : (List.range 31).all (fun j => (!( 0 < j)) || mixOk D 0 j) = true := by decide +kernel
theorem o0 : oneOk D 0 = true := by decide +kernel
theorem m1 : (List.range 31).all (fun j => (!( 1 < j)) || mixOk D 1 j) = true := by decide +kernel
theorem o1 : oneOk D 1 = true := by decide +kernel
theorem m2 : (List.range 31).all (fun j => (!( 2 < j)) || mixOk D 2 j) = true := by decide +kernel
theorem o2 : oneOk D 2 = true := by decide +kernel
theorem m3 : (List.range 31).all (fun j => (!( 3 < j)) || mixOk D 3 j) = true := by decide +kernel
theorem o3 : oneOk D 3 = true := by decide +kernel
theorem m4 : (List.range 31).all (fun j => (!( 4 < j)) || mixOk D 4 j) = true := by decide +kernel
theorem o4 : oneOk D 4 = true := by decide +kernel
