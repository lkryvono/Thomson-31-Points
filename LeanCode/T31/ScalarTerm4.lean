module
public import T31.ScalarOct4
public import T31.Offsets4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 450000
namespace T31.One.Lane
open Cert
noncomputable section

def ps (p : TP) (j v z a b c : ℕ) (d : Bool) (k : ℕ) :=
  price13 p v z (allow p j) k (lookup a b c k) d

def rawTerminal (p : TP) (j a b c : ℕ) :=
  let v := atN p.refs 160 j
  let z := atN (v >>> 104) 48 0
  let d := v.testBit 152
  let u := fun i => bif d then 0 else raw4 (costW p j) i
  let X := ps p j v z a b c d
  let top := octN (u 0) (u 1) (u 2) X 6
  bif d then Nat.blt top off else Nat.ble (top + raw4 (costW p j) 3) p.goal

theorem oct_eq (a b c : ℕ) (x : ℕ → ℕ) :
    octN a b c x 6 =
      curve c (curve b (curve a (x 0) (x 1)) (curve a (x 2) (x 3)))
        (curve b (curve a (x 4) (x 5)) (curve a (x 6) (x 7))) := by
  simp only [octN,if_neg (by decide : ¬(6:ℕ)<4),if_neg (by decide : ¬(6:ℕ)<6)]

local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
def middle (F : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (p : TP) (idx a b c d : Nat) :=
    bindN (atN p.refs 160 idx) fun v => bindN (atN (Nat.shiftRight v 104) 48 0) fun beta =>
    bindN (Nat.shiftRight d 80) fun m => bindN (atN m 56 4) fun allow =>
    bindN (atN a 12 0 +! atN b 12 0 *! 4096 +! atN c 12 0 *! 16777216) fun x =>
    bindN (atN a 12 1 -! atN a 12 0) fun r =>
    bindN (4096 *! (atN b 12 1 -! atN b 12 0)) fun s =>
    bindN (16777216 *! (atN c 12 1 -! atN c 12 0)) fun t =>
    let disc := Nat.testBit v 152
    let y := F v beta allow
    bindN (bif disc then 0 else atN m 56 0) fun u =>
    bindN (bif disc then 0 else atN m 56 1) fun w =>
    bindN (bif disc then 0 else atN m 56 2) fun z =>
    bindN (C z (C w (C u (y 0 x disc) (y 1 (x +! r) disc)) (C u (y 2 (x +! s) disc) (y 3 (x +! s +! r) disc)))
      (C w (C u (y 4 (x +! t) disc) (y 5 (x +! t +! r) disc)) (C u (y 6 (x +! t +! s) disc) (y 7 (x +! t +! s +! r) disc)))) fun top =>
    bif disc then Nat.blt top off else top +! atN m 56 3 ≤! p.goal
def tPrim (F : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (p : TP) (idx a b c : Nat) :=
  bindN (atN p.cost 360 idx) fun d =>
  (atN d 72 0 =! a +! 16777216 *! b +! 281474976710656 *! c) &&
  (Nat.testBit d 72 ||
    middle F C p idx a b c d)
def rPrim (F : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (p : TP) (j a b c : ℕ) :=
  let v := atN p.refs 160 j
  let z := atN (v >>> 104) 48 0
  let d := v.testBit 152
  let u := fun i => bif d then 0 else raw4 (costW p j) i
  let X := fun k => F v z (allow p j) k (lookup a b c k) d
  let top := C (u 2) (C (u 1) (C (u 0) (X 0) (X 1)) (C (u 0) (X 2) (X 3)))
    (C (u 1) (C (u 0) (X 4) (X 5)) (C (u 0) (X 6) (X 7)))
  bif d then Nat.blt top off else Nat.ble (top + raw4 (costW p j) 3) p.goal

theorem middle_eq (F : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (p : TP) (j a b c : ℕ)
    (s : middle F C p j a b c (atN p.cost 360 j) = true) : rPrim F C p j a b c = true := by
  unfold middle at s
  have s1 := unbind s
  have s2 := unbind s1
  have s3 := unbind s2
  have s4 := unbind s3
  have s5 := unbind s4
  have s6 := unbind s5
  have s7 := unbind s6
  have s8 := unbind s7
  have s9 := unbind s8
  have s10 := unbind s9
  have s11 := unbind s10
  have s12 := unbind s11
  exact s12

theorem partial_prim (F : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ) (C : ℕ → ℕ → ℕ → ℕ) {p : TP} {j a b c : ℕ} (h : tPrim F C p j a b c = true) :
    keyed p j (rect a b c) ∧ (skip p j = true ∨ rPrim F C p j a b c = true) := by
  unfold tPrim at h
  have q := unbind h
  obtain ⟨k,g⟩ := Bool.and_eq_true_iff.mp q
  refine ⟨Nat.eq_of_beq_eq_true k,?_⟩
  rcases Bool.or_eq_true_iff.mp g with skip|s
  · exact Or.inl skip
  right
  exact middle_eq F C p j a b c s

theorem term_eq (p : TP) (j a b c : ℕ) : terminal13 p j a b c = tPrim (price13 p) curve p j a b c := rfl
theorem raw_eq (p : TP) (j a b c : ℕ) : rawTerminal p j a b c = rPrim (price13 p) curve p j a b c := by
  unfold rawTerminal rPrim
  simp only [oct_eq,ps]
theorem scalar_test {p : TP} {j a b c : ℕ} (h : terminal13 p j a b c = true) :
    keyed p j (rect a b c) ∧ (skip p j = true ∨ rawTerminal p j a b c = true) := by
  rw [term_eq] at h
  rw [raw_eq]
  exact partial_prim _ _ h

def Upper (p : TP) (j h : ℕ) (d : Bool) (β : ℝ) (X : ℕ → ℝ) :=
  ∀ k, k < 8 → ∃ r, atN (get 168 p.values r) 40 0 = selectKey h k ∧
    let x := get 168 p.values r
    let u := supportWord x + allow p j
    (if d then (off:ℝ) + u else priceWord x + β*u) ≤ X k

def Earned (p : TP) (j h : ℕ) :=
  (∃ X Y, Upper p j h true 0 X ∧ Oct 0 0 0 X Y ∧ Y 6 < (off:ℝ)) ∨
    (∃ β : ℝ, 0 ≤ β ∧ ∃ X Y, Upper p j h false β X ∧
      Oct (curveFee p j 0) (curveFee p j 1) (curveFee p j 2) X Y ∧ Y 6 + curveFee p j 3 ≤ (p.goal:ℝ))

theorem ps_upper {p : TP} {j v z a b c : ℕ} {d : Bool} (A : Ordered a) (B : Ordered b) (C : Ordered c)
    {u w t : ℕ} (test : octN u w t (ps p j v z a b c d) 6 < bad) :
    Upper p j (rect a b c) d (if d then 0 else (z:ℝ)/scale) (fun k => (ps p j v z a b c d k:ℝ)) := by
  intro k hk
  let x := atN p.values 168 (atN v 13 k)
  have f : price13 p v z (allow p j) k (lookup a b c k) d < bad := (rowBelowTop hk).trans_lt test
  obtain ⟨eq,r⟩ := scalar_price f
  refine ⟨atN v 13 k,eq.trans (lookup_eq A B C hk),?_⟩
  cases d
  · exact r
  change (off:ℝ) + (supportWord x + allow p j) ≤ _
  rw [← add_assoc]
  exact r

theorem plain_earned {p : TP} {j h : ℕ} (s : Plain p j h) : Earned p j h := by
  obtain ⟨X,Y,z,o,t⟩ := s
  refine Or.inr ⟨0,le_rfl,X,Y,?_,o,t⟩
  intro k hk
  obtain ⟨r,a,b⟩ := z k hk
  refine ⟨r,a,?_⟩
  simp only [Bool.false_eq_true,if_false,zero_mul,add_zero]
  exact le_of_eq b.symm

end
end T31.One.Lane
