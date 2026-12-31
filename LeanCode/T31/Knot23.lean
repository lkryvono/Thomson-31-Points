module
import T31.Tree
import T31.Pool5
import T31.WaveJoin
import T31Reader
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
feed7 "Knot23.02.bin"
open Cert
noncomputable def BbMeshpge0 (i : Nat) : Nat := (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp15 else BbMeshp14) else (bif Nat.testBit i 5 then BbMeshp13 else BbMeshp12)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp11 else BbMeshp10) else (bif Nat.testBit i 5 then BbMeshp9 else BbMeshp8))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp7 else BbMeshp6) else (bif Nat.testBit i 5 then BbMeshp5 else BbMeshp4)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp3 else BbMeshp2) else (bif Nat.testBit i 5 then BbMeshp1 else BbMeshp0))))
noncomputable def BbMeshpge1 (i : Nat) : Nat := (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp31 else BbMeshp30) else (bif Nat.testBit i 5 then BbMeshp29 else BbMeshp28)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp27 else BbMeshp26) else (bif Nat.testBit i 5 then BbMeshp25 else BbMeshp24))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp23 else BbMeshp22) else (bif Nat.testBit i 5 then BbMeshp21 else BbMeshp20)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp19 else BbMeshp18) else (bif Nat.testBit i 5 then BbMeshp17 else BbMeshp16))))
noncomputable def BbMeshpge2 (i : Nat) : Nat := (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp47 else BbMeshp46) else (bif Nat.testBit i 5 then BbMeshp45 else BbMeshp44)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp43 else BbMeshp42) else (bif Nat.testBit i 5 then BbMeshp41 else BbMeshp40))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp39 else BbMeshp38) else (bif Nat.testBit i 5 then BbMeshp37 else BbMeshp36)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp35 else BbMeshp34) else (bif Nat.testBit i 5 then BbMeshp33 else BbMeshp32))))
noncomputable def BbMeshpge3 (i : Nat) : Nat := (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp63 else BbMeshp62) else (bif Nat.testBit i 5 then BbMeshp61 else BbMeshp60)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp59 else BbMeshp58) else (bif Nat.testBit i 5 then BbMeshp57 else BbMeshp56))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp55 else BbMeshp54) else (bif Nat.testBit i 5 then BbMeshp53 else BbMeshp52)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp51 else BbMeshp50) else (bif Nat.testBit i 5 then BbMeshp49 else BbMeshp48))))
noncomputable def BbMeshpge4 (i : Nat) : Nat := (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp79 else BbMeshp78) else (bif Nat.testBit i 5 then BbMeshp77 else BbMeshp76)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp75 else BbMeshp74) else (bif Nat.testBit i 5 then BbMeshp73 else BbMeshp72))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp71 else BbMeshp70) else (bif Nat.testBit i 5 then BbMeshp69 else BbMeshp68)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp67 else BbMeshp66) else (bif Nat.testBit i 5 then BbMeshp65 else BbMeshp64))))
noncomputable def BbMeshpge5 (i : Nat) : Nat := (bif Nat.testBit i 8 then BbMeshp88 else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp87 else BbMeshp86) else (bif Nat.testBit i 5 then BbMeshp85 else BbMeshp84)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then BbMeshp83 else BbMeshp82) else (bif Nat.testBit i 5 then BbMeshp81 else BbMeshp80))))
noncomputable def BbMesh (i : Nat) : Nat := atN (bif Nat.testBit i 11 then (bif Nat.testBit i 9 then (BbMeshpge5 i) else (BbMeshpge4 i)) else (bif Nat.testBit i 10 then (bif Nat.testBit i 9 then (BbMeshpge3 i) else (BbMeshpge2 i)) else (bif Nat.testBit i 9 then (BbMeshpge1 i) else (BbMeshpge0 i)))) 3256 (Nat.mod i 32)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
feed7 "Knot23.03.bin"
open Cert
noncomputable def BbSpanpge0 (i : Nat) : Nat := BbSpanp0
noncomputable def BbSpan (i : Nat) : Nat := atN (BbSpanpge0 i) 3256 (Nat.mod i 32)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
feed7 "Knot23.01.bin"
open Cert
noncomputable def BbHintspge0 (i : Nat) : Nat := (bif Nat.testBit i 11 then (bif Nat.testBit i 9 then (bif Nat.testBit i 8 then BbHintsp11 else BbHintsp10) else (bif Nat.testBit i 8 then BbHintsp9 else BbHintsp8)) else (bif Nat.testBit i 10 then (bif Nat.testBit i 9 then (bif Nat.testBit i 8 then BbHintsp7 else BbHintsp6) else (bif Nat.testBit i 8 then BbHintsp5 else BbHintsp4)) else (bif Nat.testBit i 9 then (bif Nat.testBit i 8 then BbHintsp3 else BbHintsp2) else (bif Nat.testBit i 8 then BbHintsp1 else BbHintsp0))))
noncomputable def BbHints (i : Nat) : Nat := atN (BbHintspge0 i) 80 (Nat.mod i 256)

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Cert
namespace Leaf
noncomputable def t6 : Tables := ⟨0,0,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,BbMesh,BbSpan⟩
noncomputable def d6 : Data := Pool5.bare 23 856737407976464683958083741169802769259276775393674005842125143056764869852027506638715048815462335403596545896801483220793940592541710337804982728399549547576441264483352272363368069038443705278232692175521031021386570219977895751472821592793654542860725369855625185980000000
end Leaf
