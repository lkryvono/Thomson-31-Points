module
meta import T31Reader
public import T31.IvCosts

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Cert
loadShared "AuxRad.bin"
namespace Cert
noncomputable def rad (l : Nat) : Nat :=
  bif Nat.beq l 0 then Radq0 else
  bif Nat.beq l 1 then Radq1 else
  bif Nat.beq l 2 then Radq2 else
  bif Nat.beq l 3 then Radq3 else
  bif Nat.beq l 4 then Radq4 else
  bif Nat.beq l 5 then Radq5 else
  bif Nat.beq l 6 then Radq6 else
  bif Nat.beq l 7 then Radq7 else
  bif Nat.beq l 8 then Radq8 else
  bif Nat.beq l 9 then Radq9 else
  bif Nat.beq l 10 then Radq10 else
  bif Nat.beq l 11 then Radq11 else
  bif Nat.beq l 12 then Radq12 else
  bif Nat.beq l 13 then Radq13 else
  bif Nat.beq l 14 then Radq14 else
  bif Nat.beq l 15 then Radq15 else
  bif Nat.beq l 16 then Radq16 else
  bif Nat.beq l 17 then Radq17 else
  bif Nat.beq l 18 then Radq18 else
  bif Nat.beq l 19 then Radq19 else
  bif Nat.beq l 20 then Radq20 else
  bif Nat.beq l 21 then Radq21 else
  bif Nat.beq l 22 then Radq22 else
  bif Nat.beq l 23 then Radq23 else
  0
end Cert
