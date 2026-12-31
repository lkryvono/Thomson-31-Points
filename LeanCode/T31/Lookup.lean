module
meta import T31Reader
public import T31.Authentication
public import T31.Widen

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace T31.Net

-- The numeric range of star keys is a separate obligation of bill31.
def NarrowKeys (terms key : Nat) :=
  key < 2 ^ (32*terms) ∧ ∀ i j, 29 ≤ j → j < 32 → key.testBit (32*i+j) = false

def value (t raw : Nat) := (raw >>> (96*t)) &&& (2^(32*t)-1)
def fromBill (t raw i j : Nat) := raw.testBit (96*t+(32*i+j))
def word (key raw t i j : Nat) :=
  if j < 29 then key.testBit (32*i+j) else fromBill t raw i (j-29)

theorem valueBit (raw t i j : Nat) (hj : j < 32) :
    (value t raw).testBit (32*i+j) = (decide (i<t) && fromBill t raw i j) := by
  rw [value,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,Bool.and_comm]
  simp only [show (32*i+j < 32*t) ↔ (i<t) by omega,fromBill]

theorem packedKey {q x n t i b : Nat} (small : NarrowKeys t q)
    (wide : Expanded q x 32 n) (hi : i < n) (hb : b < 64) :
    x.testBit (64*i+b) = (decide (b<29) && decide (i<t) && q.testBit (32*i+b)) := by
  have e := wide _ hi _ hb
  by_cases top : b < 32
  · rw [decide_eq_true top,Bool.true_and] at e
    by_cases ok : b < 29
    · by_cases inside : i < t
      · simpa only [decide_eq_true ok,decide_eq_true inside,Bool.true_and] using e
      · have off := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le small.1 (Nat.pow_le_pow_right (by decide)
            (show 32*t ≤ 32*i+b by omega)))
        rw [off] at e
        simpa [off] using e
    · simpa [ok] using e.trans (small.2 i b (by omega) top)
  · rw [decide_eq_false top,Bool.false_and] at e
    simpa [show ¬b<29 by omega] using e

-- The gap left by widening is at least 32 bits. No fee can spill into
-- the next key, even prior to checking the narrower admissible fee range.
theorem packedValue {v raw n t i b : Nat} (wide : Expanded (value t raw) v 32 n)
    (hi : i < n) (hb : b < 64) :
    (v <<< 29).testBit (64*i+b) =
      (decide (29 ≤ b ∧ b < 61) && decide (i<t) && fromBill t raw i (b-29)) := by
  rw [Nat.testBit_shiftLeft]
  by_cases ok : 29 ≤ b
  · rw [decide_eq_true (by omega),Bool.true_and,show 64*i+b-29 = 64*i+(b-29) by omega]
    have w : v.testBit (64*i+(b-29)) =
        (decide (b-29<32) && (value t raw).testBit (32*i+(b-29))) := wide i hi _ (by omega)
    rw [w]
    by_cases small : b < 61
    · rw [decide_eq_true (by omega),Bool.true_and,valueBit _ _ _ _ (by omega),
          decide_eq_true (show 29 ≤ b ∧ b < 61 by omega),Bool.true_and]
    · simp [small,show ¬ b-29<32 by omega]
  · rw [decide_eq_false (show ¬(29 ≤ b ∧ b < 61) by omega),Bool.false_and,Bool.false_and]
    cases i with
    | zero => rw [Nat.mul_zero,Nat.zero_add,decide_eq_false (by omega),Bool.false_and]
    | succ i =>
      have w : v.testBit (64*i+(35+b)) = false := by
        have h := wide i (by omega) (35+b) (by omega)
        rw [decide_eq_false (by omega),Bool.false_and] at h
        exact h
      rw [show 64*(i+1)+b-29 = 64*i+(35+b) by omega,w,Bool.and_false]

theorem requestBit {q t x v n raw i b : Nat} (small : NarrowKeys t q)
    (wk : Expanded q x 32 n) (wf : Expanded (value t raw) v 32 n)
    (hi : i < n) (hb : b < 64) :
    (x ||| (v <<< 29)).testBit (64*i+b) =
      (decide (b < 61) && decide (i<t) && word q raw t i b) := by
  rw [Nat.testBit_or,packedKey small wk hi hb,packedValue wf hi hb,word]
  by_cases e : b<29
  · simp [e,show ¬29≤b by omega,show b<61 by omega]
  · simp [e,show 29≤b by omega]

theorem initialBit (s : Size31) (d : Data31) (q : Nat) (small : NarrowKeys s.terms q)
    (fits : s.terms+s.entries ≤ 2^s.logNet) (i j : Nat) (hi : i < 2^s.logNet) (hj : j < 64) :
    (initial s d q).testBit (64*i+j) =
    if i < 2^s.logNet-s.entries then
      decide (j<61) && decide (i<s.terms) && word q d.bill s.terms i j
    else d.price.testBit (64*(i-(2^s.logNet-s.entries))+j) := by
  let k := s.logNet
  let t := s.terms
  let o := 2^s.logNet-s.entries
  let a := mask31 (Nat.shiftLeft 64 k)
  have feeEq : Nat.land (Nat.shiftRight d.bill (Nat.mul s.terms 96)) (mask31 (Nat.mul s.terms 32)) =
      value t d.bill := by
    change (d.bill >>> (t*96)) &&& ((1 <<< (t*32))-1) = _
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_comm t 96,Nat.mul_comm t 32]
    rfl
  have sh : Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 s.logNet) s.entries) 6 = 64*o := by
    change ((1 <<< s.logNet)-s.entries) <<< 6 = _
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_comm]
  have inc : 2^(32*t) ≤ (2:Nat)^(32*2^k) :=
    Nat.pow_le_pow_right (by decide) (by unfold k t; omega)
  have wk := wideExp k q (Nat.lt_of_lt_of_le small.1 inc)
  have fc : value t d.bill < 2^(32*t) := by
    unfold value
    apply Nat.and_lt_two_pow
    have := Nat.two_pow_pos (32*t)
    omega
  have wf := wideExp k _ (Nat.lt_of_lt_of_le fc inc)
  unfold initial
  simp only [feeEq,sh]
  change ((widen31 k a q ||| (widen31 k a (value t d.bill) <<< 29)) |||
          (d.price <<< (64*o))).testBit (64*i+j) = _
  rw [Nat.testBit_or,requestBit small wk wf hi hj,Nat.testBit_shiftLeft]
  split
  · rw [decide_eq_false (show ¬64*i+j ≥ 64*o by unfold o; omega),Bool.false_and,Bool.or_false]
  · rw [decide_eq_false (show ¬i<s.terms by omega),Bool.and_false,Bool.false_and,Bool.false_or,
      decide_eq_true (show 64*i+j ≥ 64*o by unfold o; omega),Bool.true_and,
      show 64*i+j-64*o = 64*(i-o)+j by unfold o; omega]

theorem lookupFits (s : Size31) (d : Data31) (q : Nat) (ok : lookup31 s d q = 0) :
    s.terms+s.entries ≤ 2^s.logNet := by
  have h : s.terms+s.entries - (1 <<< s.logNet) = 0 := (Nat.or_eq_zero_iff.mp ok).1
  rw [Nat.shiftLeft_eq,Nat.one_mul] at h
  omega

def Match (s : Size31) (d : Data31) (q i z : Nat) : Prop :=
  z < s.entries ∧ tagged d.price z ∧ ∀ j, j < 53 →
    d.price.testBit (64*z+j) = word q d.bill s.terms i j

theorem lookupMatches (s : Size31) (d : Data31) (q : Nat)
    (ok : lookup31 s d q = 0) (small : NarrowKeys s.terms q) (i : Nat) (hi : i < s.terms) :
    ∃ z, Match s d q i z := by
  have fits := lookupFits s d q ok
  have ineq : i < 2^s.logNet := by omega
  have live : i < 2^s.logNet-s.entries := by omega
  obtain ⟨k,lt,tag,a⟩ := lookupAuthenticated s d q ok i ineq
  have bit := initialBit s d q small fits k 63 lt (by decide)
  unfold tagged at tag
  rw [bit] at tag
  split at tag
  · contradiction
  · rename_i high
    let z := k-(2^s.logNet-s.entries)
    refine ⟨z,by unfold z; omega,tag,fun j hj => ?_⟩
    have eq := a j (by omega)
    rw [initialBit s d q small fits _ _ ineq (by omega),if_pos live,
      decide_eq_true (by omega),decide_eq_true hi,Bool.true_and,Bool.true_and,
      initialBit s d q small fits _ _ lt (by omega),if_neg high] at eq
    exact eq.symm

theorem searchMatches (t : Tables31) (b : Size31) (d : Data31)
    (ok : check31 t b d = 0)
    (small : NarrowKeys b.terms (price31 t b d (levels31 t d b.levels)).key)
    (i : Nat) (hi : i < b.terms) :
    ∃ z, Match b d (price31 t b d (levels31 t d b.levels)).key i z :=
  lookupMatches b d _ (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp ok).2).2 small i hi

end T31.Net
