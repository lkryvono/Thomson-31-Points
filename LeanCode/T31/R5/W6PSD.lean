module
public import T31.Certificates.R5.W6
import all T31.Certificates.R5.W6

@[expose] public section
namespace T31.Ball.Cert.W6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem psd : CAP.BallPSD.check params D.rows cols = true := by decide +kernel
end T31.Ball.Cert.W6
