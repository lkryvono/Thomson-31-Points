module
public import T31.NetStamp4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
namespace Cert.Net
abbrev Inv := Nat → Nat → Nat × Nat
abbrev V := Fin 31
abbrev E := Fin 87
noncomputable def test {n : Nat} (f : Fin n → Bool) := (List.finRange n).all f
noncomputable def readV (a : Nat) (i : V) : V := Fin.ofNat 31 (act a i)
noncomputable def readE (a : Nat) (i : E) : E := Fin.ofNat 87 (atN a 8 i)
noncomputable def endV (a : Nat) (i : E) (k : Nat) : V := Fin.ofNat 31 (atN (atN a 20 i) 5 k)
noncomputable def lo (a : Nat) (i : E) := at40 a (2*i.val)
noncomputable def hi (a : Nat) (i : E) := at40 a (2*i.val+1)
noncomputable def unordered (p q r s : V) := (p == r && q == s) || (p == s && q == r)
noncomputable def same (a b : Nat) (v : V → V) (i j : E) (k : Nat) :=
  unordered (v (endV a i k)) (v (endV a i (k+1))) (endV b j k) (endV b j (k+1))
noncomputable def link (h : Inv) (a b : Stamp) (p m : Nat) :=
  test (fun i => readV (h p m).1 (readV p i) == i) &&
  test (fun i =>
    let j := readE m i
    readE (h p m).2 j == i && same a.e b.e (readV p) i j 0 && same a.e b.e (readV p) i j 2 &&
      decide (lo b.b j ≤ lo a.b i) && decide (hi a.b i ≤ hi b.b j))
noncomputable def leftBox (b i t : Nat) := b - Nat.shiftLeft (at40 b (2*i+1)-t) (80*i+40)
noncomputable def rightBox (b i t : Nat) := b + Nat.shiftLeft (t-at40 b (2*i)) (80*i)
noncomputable def cuts (b i t x y : Nat) :=
  test (fun j => (lo x j == lo b j) && (hi y j == hi b j) &&
    (hi x j == if j.val == i then t else hi b j) &&
    (lo y j == if j.val == i then t else lo b j))
noncomputable def down (h : Inv) (lib : List Stamp) (e : Nat) : Cut → Nat → Bool
  | .leaf i p m,b => match lib[i]? with
    | none => false
    | some s => link h ⟨e,b⟩ s p m
  | .fork i t l u,b => bindN (leftBox b i t) fun x => bindN (rightBox b i t) fun y =>
      cuts b i t x y && down h lib e l x && down h lib e u y
noncomputable def proveAll (h : Inv) (e goal : Nat) : List Stamp → List (Nat × Cut) → Bool
  | lib,[] => match lib with
    | [] => false
    | s::_ => (s.e == e) && (s.b == goal)
  | lib,(b,t)::ts => down h lib e t b && proveAll h e goal (⟨e,b⟩::lib) ts
end Cert.Net
