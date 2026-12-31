module
import T31.WaveJoin
import all T31.Knot23
import all T31.Certificates.Wave.Wave23x0
import all T31.Certificates.Wave.Wave23x6
import all T31.Certificates.Wave.Wave23x12
import all T31.Certificates.Wave.Wave23x18
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Cert
namespace Leaf
theorem packet6 : Wave.batch d6 t6 BbHints 0 (d6.k-1) = true :=
  @Wave.append d6 t6 BbHints 21 claim21 (@Wave.append d6 t6 BbHints 20 claim20 (@Wave.append d6 t6 BbHints 19 claim19 (@Wave.append d6 t6 BbHints 18 claim18 (@Wave.append d6 t6 BbHints 17 claim17 (@Wave.append d6 t6 BbHints 16 claim16 (@Wave.append d6 t6 BbHints 15 claim15 (@Wave.append d6 t6 BbHints 14 claim14 (@Wave.append d6 t6 BbHints 13 claim13 (@Wave.append d6 t6 BbHints 12 claim12 (@Wave.append d6 t6 BbHints 11 claim11 (@Wave.append d6 t6 BbHints 10 claim10 (@Wave.append d6 t6 BbHints 9 claim9 (@Wave.append d6 t6 BbHints 8 claim8 (@Wave.append d6 t6 BbHints 7 claim7 (@Wave.append d6 t6 BbHints 6 claim6 (@Wave.append d6 t6 BbHints 5 claim5 (@Wave.append d6 t6 BbHints 4 claim4 (@Wave.append d6 t6 BbHints 3 claim3 (@Wave.append d6 t6 BbHints 2 claim2 (@Wave.append d6 t6 BbHints 1 claim1 (@Wave.append d6 t6 BbHints 0 claim0 ((show Wave.batch d6 t6 BbHints 0 0 = true from rfl)))))))))))))))))))))))
end Leaf
