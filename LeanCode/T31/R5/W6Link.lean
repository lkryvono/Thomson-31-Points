module
import all T31.Certificates.R5.W6
public import T31.R5.W6Charts
public import T31.R5.Bind
public import T31.Certificates.Ball.RData
import all T31.Certificates.Ball.RData

@[expose] public section

namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem bind_checked : binds T D Audit.spec2.W = true := by decide +kernel
end T31.Ball.Cert.W6
