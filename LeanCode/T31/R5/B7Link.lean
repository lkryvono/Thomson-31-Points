module
import all T31.Certificates.R5.B7
public import T31.R5.B7Charts
public import T31.R5.Bind
public import T31.Certificates.Ball.RData
import all T31.Certificates.Ball.RData

@[expose] public section

namespace T31.Ball.Cert.B7
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem bind_checked : binds T D Audit.spec1.W = true := by decide +kernel
end T31.Ball.Cert.B7
