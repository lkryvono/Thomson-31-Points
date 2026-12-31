module
public import T31.NetPaid8
@[expose] public section
namespace T31.NetPaid
open Cert
abbrev Entry := Nat × List Stamp
def Covers (z : List Entry) := ∀ p ∈ z, Routed p.1 p.2
theorem single {c : Nat} {s : List Stamp} (r : Routed c s) : Covers [(c,s)] := by
  intro p h
  have e : p=(c,s) := List.mem_singleton.mp h
  subst p
  exact r
theorem together {x y : List Entry} (a : Covers x) (b : Covers y) : Covers (x ++ y) := by
  intro p h
  exact (List.mem_append.mp h).elim (a p) (b p)
end T31.NetPaid
