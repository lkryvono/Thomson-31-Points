module
public import T31.Check

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
structure Stamp where
  (e b : Nat)
inductive Cut where
  | leaf (id pv pe : Nat)
  | fork (i t : Nat) (l h : Cut)
noncomputable def act (p i : Nat) := atN p 5 i
end Cert
