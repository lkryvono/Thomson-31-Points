module
meta import T31Reader
public import T31.Transpose

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T31.Search.Packed

def weight (i j x : Nat) := (bit x i j).toNat
def pop (i j : Nat) (xs : List Nat) := (xs.map (weight i j)).sum

def compress (u : Nat) : List Nat → Nat × List Nat
  | [] => (u,[])
  | [v] => (u ^^^ v,[u &&& v])
  | v::z::rest =>
    let t := u ^^^ v
    let r := compress (t ^^^ z) rest
    (r.1, ((u &&& v) ||| (t &&& z)) :: r.2)

theorem fullAdder (i j u v z : Nat) :
    weight i j u + weight i j v + weight i j z =
    weight i j (u ^^^ v ^^^ z) + 2 * weight i j ((u &&& v) ||| ((u ^^^ v) &&& z)) := by
  simp only [weight,bit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases u.testBit (32*i+j) <;> cases v.testBit (32*i+j) <;> cases z.testBit (32*i+j) <;> rfl

theorem compressEq (i j u : Nat) (xs : List Nat) :
    weight i j u + pop i j xs =
      weight i j (compress u xs).1 + 2*pop i j (compress u xs).2 := by
  match xs with
  | [] => simp [compress,pop]
  | [v] =>
      simp only [compress,pop,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero,
        weight,bit,Nat.testBit_xor,Nat.testBit_and]
      cases u.testBit (32*i+j) <;> cases v.testBit (32*i+j) <;> rfl
  | v::z::rest =>
      have recu := compressEq i j (u ^^^ v ^^^ z) rest
      have add := fullAdder i j u v z
      simp only [pop,compress,List.map_cons,List.sum_cons] at recu ⊢
      omega
termination_by xs.length

def layer (xs : List Nat) : Nat × List Nat :=
  match xs.reverse with
  | [] => (0,[])
  | u::rest => compress u rest

theorem layerEq (i j : Nat) (xs : List Nat) :
    pop i j xs = weight i j (layer xs).1 + 2 * pop i j (layer xs).2 := by
  have move : pop i j xs = pop i j xs.reverse := by simp [pop]
  rw [move,layer]
  cases xs.reverse with
  | nil => simp [pop,weight,bit]
  | cons u rest =>
    change pop i j (u::rest) = _
    rw [show pop i j (u::rest) = weight i j u + pop i j rest by simp [pop]]
    exact compressEq _ _ _ _

structure Planes where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def pack5 (xs : List Nat) : Planes :=
  let p := layer xs
  let q := layer p.2
  let r := layer q.2
  let s := layer r.2
  ⟨p.1,q.1,r.1,s.1,(layer s.2).1⟩

theorem lenC (u : Nat) (xs : List Nat) : (compress u xs).2.length = (xs.length+1)/2 := by
  match xs with
  | [] => rfl
  | [_] => simp [compress]
  | v::z::rest =>
    simp only [compress,List.length_cons,lenC (u ^^^ v ^^^ z) rest]
    omega
termination_by xs.length

theorem lenL (xs : List Nat) : (layer xs).2.length = xs.length / 2 := by
  have l : xs.reverse.length = xs.length := List.length_reverse
  rw [layer]
  cases h : xs.reverse with
  | nil => rw [h] at l; simp at l; simp [←l]
  | cons u rest =>
    rw [h,List.length_cons] at l
    exact (lenC u rest).trans (congrArg (· / 2) l)

def total (i j : Nat) (p : Planes) :=
  weight i j p.a + 2*weight i j p.b + 4*weight i j p.c + 8*weight i j p.d + 16*weight i j p.e

theorem countEq (i j : Nat) (xs : List Nat) (n : xs.length = 31) :
    total i j (pack5 xs) = pop i j xs := by
  let q := (layer xs).2
  let r := (layer q).2
  let s := (layer r).2
  let t := (layer s).2
  have endz : (layer t).2 = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [t,s,r,q,lenL,n]
  have p := layerEq i j xs
  have p1 := layerEq i j q
  have p2 := layerEq i j r
  have p3 := layerEq i j s
  have p4 := layerEq i j t
  rw [endz, show pop i j [] = 0 by rfl] at p4
  change weight i j (layer xs).1 + 2*weight i j (layer q).1 + 4*weight i j (layer r).1 +
    8*weight i j (layer s).1 + 16*weight i j (layer t).1 = _
  simp only [t,s,r,q] at p1 p2 p3 p4 ⊢
  omega

end T31.Search.Packed

namespace T31.Search.Packed
def threshold (p : Planes) : Nat → Nat
 | 3 => p.d ||| p.c ||| (p.a &&& p.b)
 | 4 => p.d ||| p.c
 | 5 => p.d ||| (p.c &&& (p.a ||| p.b))
 | 6 => p.d ||| (p.c &&& p.b)
 | 7 => p.d ||| (p.c &&& p.a &&& p.b)
 | _ => p.d ||| p.e

theorem digits (i j : Nat) (p : Planes) :
    (bit (threshold p 8) i j = true ↔ 8 ≤ total i j p) ∧
    (total i j p ≤ 8 → ∀ g, 3 ≤ g → g ≤ 7 →
      (bit (threshold p g) i j = true ↔ g ≤ total i j p)) := by
  let value := fun a b c d e : Bool =>
    a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat
  have t : ∀ a b c d e : Bool,
      ((d || e) = true ↔ 8 ≤ value a b c d e) ∧
      (value a b c d e ≤ 8 →
      ((d || c || (a && b)) = true ↔ 3 ≤ value a b c d e) ∧
      ((d || c) = true ↔ 4 ≤ value a b c d e) ∧
      ((d || (c && (a || b))) = true ↔ 5 ≤ value a b c d e) ∧
      ((d || (c && b)) = true ↔ 6 ≤ value a b c d e) ∧
      ((d || (c && a && b)) = true ↔ 7 ≤ value a b c d e)) := by decide +kernel
  obtain ⟨eq,h⟩ := t (bit p.a i j) (bit p.b i j) (bit p.c i j) (bit p.d i j) (bit p.e i j)
  constructor
  · simp only [threshold,bit,Nat.testBit_or]
    exact eq
  · intro small g lo hi
    obtain ⟨h3,h4,h5,h6,h7⟩ := h small
    have e : g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;>
      simp only [threshold,bit,Nat.testBit_or,Nat.testBit_and] <;> assumption

theorem counts (i j : Nat) (xs : List Nat) (n : xs.length = 31) :
    (bit (threshold (pack5 xs) 8) i j = true ↔ 8 ≤ pop i j xs) ∧
    (pop i j xs ≤ 8 → ∀ g, 3 ≤ g → g ≤ 7 →
      (bit (threshold (pack5 xs) g) i j = true ↔ g ≤ pop i j xs)) := by
  rw [←countEq i j xs n]
  exact digits i j _

end T31.Search.Packed
