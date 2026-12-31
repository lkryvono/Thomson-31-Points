module
public import T31.TreeNet4
public import T31.LabelCore
@[expose] public section
namespace T31.NetPaid
open Cert Cert.Net
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000

def matchFace (a b c : V) (t : Labels.Trio) :=
  let v := Fin.ofNat 31 t.i
  let w := Fin.ofNat 31 t.j
  let z := Fin.ofNat 31 t.k
  ((v == a) && unordered w z b c) || ((v == b) && unordered w z a c) || ((v == c) && unordered w z a b)
def labels (s e root : Nat) :=
  Net.test fun i : E =>
    let a := endV e i 0
    let b := endV e i 1
    let c := endV e i 2
    let d := endV e i 3
    decide (c ≠ d) && (Labels.faces s).any (matchFace a b c) && (Labels.faces s).any (matchFace a b d) &&
     decide (Net.lo root i ≤ 51900000000) && decide (106230000000 ≤ Net.hi root i)

def Routed (c : Nat) (lib : List Stamp) : Prop :=
  ∃ (e root : Nat) (h : Inv) (ts : List (Nat × Cut)),
     labels c e root = true ∧ proveAll h e root lib ts = true

theorem stitch (v : Inv) (e root : Nat) (lib : List Stamp) (b : Nat) (t : Cut)
    (tail : List (Nat × Cut)) (local_ok : down v lib e t b = true)
    (rest : proveAll v e root (⟨e,b⟩ :: lib) tail = true) :
    proveAll v e root lib ((b,t)::tail) = true := by
  rw [proveAll, local_ok, rest]
  rfl

end
end T31.NetPaid
