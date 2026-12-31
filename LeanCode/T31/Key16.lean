module
public import T31.Ord16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP
noncomputable section

def radix (f : Bool) := if f then 6 else 9
def count (f : Bool) := if f then 36 else 72
def lab (f : Bool) (x j : ℕ) := radix f * upperNib x j + low x j
def labs (f : Bool) (n T j : ℕ) :=
  Nat.add (Nat.mul (radix f) (F.col n T (Nat.add (base j) 4) 4)) (F.col n T (base j) 4)
def key (f : Bool) (x : ℕ) := lex (lab f x 0) (lab f x 1) (lab f x 2)
def keyVector (f : Bool) (n T : ℕ) :=
  Nat.add (Nat.add (Nat.mul 16384 (labs f n T 0)) (Nat.mul 128 (labs f n T 1))) (labs f n T 2)
def orderedBits (f : Bool) (n T : ℕ) :=
  Nat.land (F.ge n (labs f n T 1) (labs f n T 0)) (F.ge n (labs f n T 2) (labs f n T 1))
def asc (n k : ℕ) :=
  let m := Nat.sub n 1
  let next := Nat.shiftRight k 96
  let old := Nat.land k (F.mask (Nat.mul 96 m))
  Nat.beq (F.ge m next (Nat.add old (F.ones m))) (F.high m)
def keys (f : Bool) (n T : ℕ) :=
  every (fun j => Nat.beq (validBits f n T j) (F.high n)) 3 &&
    Nat.beq (orderedBits f n T) (F.high n) && asc n (keyVector f n T)
variable {f : Bool} {n T i j : ℕ}

theorem count_le (f : Bool) : count f ≤ 128 := by cases f <;> decide
theorem labs_eq (f : Bool) (n T : ℕ) (hj : j<3) :
    labs f n T j = packSum 96 n (fun i => lab f (row T i) j) := by
  change radix f * F.col n T (Nat.add (base j) 4) 4 + F.col n T (base j) 4 = _
  rw [hiCol _ _ hj,loCol _ _ hj,← packSum_mul,← packSum_add]
  rfl
theorem key_eq (f : Bool) (n T : ℕ) :
    keyVector f n T = packSum 96 n (fun i => key f (row T i)) := by
  change 16384 * labs f n T 0 + 128 * labs f n T 1 + labs f n T 2 = _
  rw [labs_eq _ _ _ (by decide : 0<3),labs_eq _ _ _ (by decide : 1<3),
    labs_eq _ _ _ (by decide : 2<3),← packSum_mul,← packSum_mul,← packSum_add,← packSum_add]
  rfl

theorem lab_lt (z : keys f n T = true) (hi : i<n) (hj : j<3) :
    lab f (row T i) j < count f := by
  simp only [keys,Bool.and_eq_true] at z
  have e := all_true z.1.1 j hj
  rw [Nat.beq_eq] at e
  have t := validBits_le hj hi (show flag i (validBits f n T j) by rw [e]; exact flag_high hi)
  cases f <;> simp only [count,lab,radix,ite_true,Bool.false_eq_true,ite_false] at t ⊢ <;> omega

theorem ordered (z : keys f n T = true) (hi : i<n) :
    Ordered (count f) (lab f (row T i) 0) (lab f (row T i) 1) (lab f (row T i) 2) := by
  have small : ∀ j, j<3 → ∀ i<n, lab f (row T i) j < 2^95 :=
    fun j hj i hi => (lab_lt z hi hj).trans_le ((count_le f).trans (by decide))
  have a := z
  simp only [keys,Bool.and_eq_true,Nat.beq_eq] at a
  have e := show flag i (orderedBits f n T) by rw [a.1.2]; exact flag_high hi
  rw [orderedBits,flag_and] at e
  exact ⟨(flag_ge (labs_eq f n T (by decide : 1<3)) (labs_eq f n T (by decide : 0<3))
      (small _ (by decide)) (small _ (by decide)) hi).mp e.1,
    (flag_ge (labs_eq f n T (by decide : 2<3)) (labs_eq f n T (by decide : 1<3))
      (small _ (by decide)) (small _ (by decide)) hi).mp e.2,lab_lt z hi (by decide)⟩
end
end T31.Lanes
