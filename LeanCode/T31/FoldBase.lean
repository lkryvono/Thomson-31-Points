module
meta import T31Reader
public import T31.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure FoldHints31 where
  status : Nat
  faces : Nat
  lengths : Nat
  exchanges : Nat

structure FoldTable31 where
  totals : Nat
  weights : Nat
  base : Nat
  perFace : Nat

structure Charge31 where
  bad : Nat
  amount : Nat
  target : Nat
  keys : Nat

circuit31 "FoldBase.bin"
