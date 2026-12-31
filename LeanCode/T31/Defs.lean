module
meta import T31Reader

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure State31 where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat
  q10 : Nat
  q11 : Nat
  q12 : Nat
  q13 : Nat
  q14 : Nat
  q15 : Nat
  q16 : Nat
  q17 : Nat
  q18 : Nat
  q19 : Nat
  q20 : Nat
  q21 : Nat
  q22 : Nat
  q23 : Nat
  q24 : Nat
  q25 : Nat
  q26 : Nat
  q27 : Nat
  q28 : Nat
  q29 : Nat
  q30 : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  l4 : Nat
  l5 : Nat
  l6 : Nat
  l7 : Nat
  cap6 : Nat
  active : Nat
  bad : Nat
  paid : Nat
  dying : Nat
  lane : Nat

structure Move31 where
  mask : Nat
  distance : Nat

structure Tables31 where
  d4 : Nat
  d5 : Nat
  d6 : Nat
  d7 : Nat
  d8 : Nat

structure Hints31 where
  width : Nat
  one : Nat
  b : Nat
  todo : Nat
  left : Nat
  code : Nat

structure Star31 where
  width : Nat
  one : Nat
  todo : Nat
  first : Nat
  second : Nat
  fee : Nat

structure Bill31 where
  bad : Nat
  key : Nat

structure Width31 where
  bits : Nat

-- Build the fixed, data-independent straight-line functions, using only
-- Nat arithmetic, parameters, projections and constructors. Lean checks the definitions.
