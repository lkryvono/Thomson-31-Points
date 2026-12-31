module
public import T31.R6.Leg35
public import T31.PriceForm
public import T31.P16Real

@[expose] public section

namespace T31.Rims.Outer
open Face Two
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Params where
  k : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  u : ℤ
  v : ℤ
  w : ℤ

structure Cuts where
  zero : List ℤ
  short : List ℤ
  first : List ℤ
  second : List ℤ
structure Table where
  h : List ℤ
  raw : Poly
  inputs : Params
  cuts : Cuts

abbrev K : ℤ := 590295810358705651712
def verify (h : List ℤ) (p : Poly) :=
  h.length == 35 && (Two.lin h basis).length == 35 &&
  isZero (sub (hom [2,0,-1] [2] (Two.lin h basis)).1 p)

theorem identity {h : List ℤ} {p : Poly} (cert : verify h p = true) (r : ℝ) :
    ev p r = K * ser h (1-r^2/2) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq] at cert
  have t := ev_zero cert.2 r
  have s := hom_fst [2,0,-1] [2] (Two.lin h basis) r (y:=1-r^2/2) (by simp;ring)
  rw [ev_sub,s,cert.1.2,ev_lin35 h cert.1.1] at t
  norm_num [K] at t ⊢
  linarith

def diff (p : Poly) (a b : ℤ) : Poly :=
  (1000000000000*K) :: (Two.add (smul (-100) p) (smul (-K) [a,0,-b]))
abbrev den : ℤ := 1073741824000
abbrev first : ℤ := 914828034048
def ok (p : Poly) (a b : ℤ) (l : List ℤ) :=
  (last first l == 2*den) && posCuts (diff p a b) den first l
def positive (t : Table) :=
  ok t.raw 0 0 t.cuts.zero && ok t.raw (98*t.inputs.k) (100*t.inputs.k) t.cuts.short &&
  ok t.raw (100*t.inputs.a) (100*t.inputs.b) t.cuts.first &&
  ok t.raw (100*t.inputs.c) (100*t.inputs.d) t.cuts.second

namespace Table
variable (t : Table)
noncomputable def data : Coeff := ⟨34,fun l => (t.h.getD l 0:ℝ)/P16.S,
  t.inputs.k/P16.S,t.inputs.a/P16.S,t.inputs.b/P16.S,t.inputs.c/P16.S,t.inputs.d/P16.S,
  0.224,t.inputs.u/P16.S,t.inputs.v/P16.S,t.inputs.w/P16.S⟩
noncomputable def p := t.data.price
end Table
end T31.Rims.Outer
