module
meta import T31Reader
public import T31.Tree

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
loadShared "IvCosts.bin"
open Cert
noncomputable def IvCostspge0 (i : Nat) : Nat := (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp15 else IvCostsp14) else (bif Nat.testBit i 5 then IvCostsp13 else IvCostsp12)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp11 else IvCostsp10) else (bif Nat.testBit i 5 then IvCostsp9 else IvCostsp8))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp7 else IvCostsp6) else (bif Nat.testBit i 5 then IvCostsp5 else IvCostsp4)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp3 else IvCostsp2) else (bif Nat.testBit i 5 then IvCostsp1 else IvCostsp0))))
noncomputable def IvCostspge1 (i : Nat) : Nat := (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp31 else IvCostsp30) else (bif Nat.testBit i 5 then IvCostsp29 else IvCostsp28)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp27 else IvCostsp26) else (bif Nat.testBit i 5 then IvCostsp25 else IvCostsp24))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp23 else IvCostsp22) else (bif Nat.testBit i 5 then IvCostsp21 else IvCostsp20)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp19 else IvCostsp18) else (bif Nat.testBit i 5 then IvCostsp17 else IvCostsp16))))
noncomputable def IvCostspge2 (i : Nat) : Nat := (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then IvCostsp35 else IvCostsp34) else (bif Nat.testBit i 5 then IvCostsp33 else IvCostsp32))
noncomputable def IvCosts (i : Nat) : Nat := atN (bif Nat.testBit i 10 then (IvCostspge2 i) else (bif Nat.testBit i 9 then (IvCostspge1 i) else (IvCostspge0 i))) 960 (Nat.mod i 32)
