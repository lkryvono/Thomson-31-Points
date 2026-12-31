module
meta import T31Reader
public import T31.StarBytes

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Star
open T31.Net
-- A width check is only needed on the particular billed term.
-- Other terms still fit 32 bits and cannot set bit 63.
theorem localKey {q x n t i b : Nat} (small : FitsWord t q) (on : b<32 → i<t → lane q i < 2^29)
    (wide : Expanded q x 32 n) (hi : i < n) (hb : b < 64) :
    x.testBit (64*i+b) = (decide (b<29) && decide (i<t) && q.testBit (32*i+b)) := by
  have e := wide _ hi _ hb
  by_cases top : b < 32
  · rw [decide_eq_true top,Bool.true_and] at e
    by_cases ok : b < 29
    · by_cases inside : i < t
      · simpa only [decide_eq_true ok,decide_eq_true inside,Bool.true_and] using e
      · have off := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide)
            (show 32*t ≤ 32*i+b by omega)))
        rw [off] at e
        simpa [off] using e
    · have h : q.testBit (32*i+b) = false := by
        by_cases ins : i<t
        · change bit q i b=false
          rw [←laneBit _ _ top]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (on top ins)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        exact noHigh small (by omega)
      simpa [ok] using e.trans h
  · rw [decide_eq_false top,Bool.false_and] at e
    simpa [show ¬b<29 by omega] using e

theorem localRequest {q t x v n raw i b : Nat} (small : FitsWord t q) (on : b<32 → i<t → lane q i < 2^29)
    (wk : Expanded q x 32 n) (wf : Expanded (value t raw) v 32 n)
    (hi : i < n) (hb : b < 64) :
    (x ||| (v <<< 29)).testBit (64*i+b) =
      (decide (b < 61) && decide (i<t) && word q raw t i b) := by
  rw [Nat.testBit_or,localKey small on wk hi hb,packedValue wf hi hb,word]
  by_cases e : b<29
  · simp [e,show ¬29≤b by omega,show b<61 by omega]
  · simp [e,show 29≤b by omega]

theorem localInitial (s : Size31) (d : Data31) (q : Nat) (small : FitsWord s.terms q)
    (fits : s.terms+s.entries ≤ 2^s.logNet) (i j : Nat) (hi : i < 2^s.logNet) (hj : j < 64)
    (on : j<32 → i<s.terms → lane q i<2^29) :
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
  have wk := wideExp k q (Nat.lt_of_lt_of_le small inc)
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
  rw [Nat.testBit_or,localRequest small on wk wf hi hj,Nat.testBit_shiftLeft]
  split
  · rw [decide_eq_false (show ¬64*i+j ≥ 64*o by unfold o; omega),Bool.false_and,Bool.or_false]
  · rw [decide_eq_false (show ¬i<s.terms by omega),Bool.and_false,Bool.false_and,Bool.false_or,
      decide_eq_true (show 64*i+j ≥ 64*o by unfold o; omega),Bool.true_and,
      show 64*i+j-64*o = 64*(i-o)+j by unfold o; omega]

theorem localMatch (s : Size31) (d : Data31) (q : Nat)
    (ok : lookup31 s d q = 0) (small : FitsWord s.terms q) (i : Nat) (hi : i < s.terms)
    (key : lane q i<2^29) :
    ∃ z, Match s d q i z := by
  have fits := lookupFits s d q ok
  have ineq : i < 2^s.logNet := by omega
  have live : i < 2^s.logNet-s.entries := by omega
  obtain ⟨k,lt,tag,a⟩ := lookupAuthenticated s d q ok i ineq
  have bit := localInitial s d q small fits k 63 lt (by decide) (by intros;omega)
  unfold tagged at tag
  rw [bit] at tag
  split at tag
  · contradiction
  · rename_i high
    let z := k-(2^s.logNet-s.entries)
    refine ⟨z,by unfold z; omega,tag,fun j hj => ?_⟩
    have eq := a j (by omega)
    rw [localInitial s d q small fits _ _ ineq (by omega) (fun _ _ => key),if_pos live,
      decide_eq_true (by omega),decide_eq_true hi,Bool.true_and,Bool.true_and,
      localInitial s d q small fits _ _ lt (by omega) (by intros; omega),if_neg high] at eq
    exact eq.symm

end T31.Search.Packed.Star
