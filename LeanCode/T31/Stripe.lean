module
meta import T31Reader
public import T31.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
namespace T31.Net

-- Low bit of every 64-bit slot. No bound on packet length.
def units (n : Nat) := (2^(64*n)-1)/18446744073709551615

theorem unitsExact (n : Nat) :
    2^(64*n) = 18446744073709551615 * units n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold units
    rw [Nat.mul_succ,Nat.pow_add,ih]
    omega

theorem unitsBound (n : Nat) : units n < 2^(64*n) := by
  rw [unitsExact]; omega

theorem unitsAdd (a b : Nat) : units (a+b) = 2^(64*a)*units b + units a := by
  have h := unitsExact (a+b)
  rw [Nat.mul_add,Nat.pow_add,unitsExact b,Nat.mul_add,Nat.mul_one,
    Nat.mul_left_comm _ 18446744073709551615,unitsExact a] at h
  rw [unitsExact a]
  omega

theorem unitsBit (n i j : Nat) (hj : j < 64) :
    (units n).testBit (64*i+j) = (decide (i<n) && decide (j = 0)) := by
  induction n generalizing i with
  | zero => change (0 : Nat).testBit _ = _; simp
  | succ n ih =>
    rw [Nat.add_comm n 1,unitsAdd,Nat.testBit_two_pow_mul_add _ (unitsBound 1)]
    cases i with
    | zero =>
      rw [if_pos (by omega)]
      change (1 : Nat).testBit (64*0+j) = _
      rw [Nat.mul_zero,Nat.zero_add,decide_eq_true (by omega),Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq]
    | succ i =>
      rw [if_neg (by omega),show 64*(i+1)+j-64*1 = 64*i+j by omega,ih]
      rw [Nat.add_comm 1 n]
      simp
-- Each stripe is a run of d selected slots followed by d unselected slots.
def stripe (d : Nat) : Nat → Nat
 | 0 => 0
 | r+1 => 2^(64*(2*d))*stripe d r + units d

theorem stripeExact (d r : Nat) :
    (2^(64*d)+1)*stripe d r = units (2*d*r) := by
  induction r with
  | zero => rw [stripe,Nat.mul_zero,Nat.mul_zero]; rfl
  | succ r ih =>
    rw [stripe,Nat.mul_add,Nat.mul_left_comm _ (2^(64*(2*d))),ih,
      Nat.mul_succ (2*d) r,Nat.add_comm (2*d*r),unitsAdd]
    have hd : units (2*d) = (2^(64*d)+1)*units d := by
      rw [Nat.two_mul,unitsAdd,Nat.add_mul,Nat.one_mul]
    rw [hd]

theorem stripeDiv {k l : Nat} (hl : l < k) :
    units (2^k) / (Nat.succ (2^(64*(2^l)))) = stripe (2^l) (2^(k-(l+1))) := by
  have fact : 2^k = 2 * 2^l * 2^(k-(l+1)) := by
    rw [← Nat.pow_succ',← Nat.pow_add,show l+1+(k-(l+1)) = k by omega]
  rw [fact,← stripeExact,Nat.mul_comm]
  exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)

theorem stripeStep (d r i j : Nat) (j0 : j < 64) :
    (stripe d (r+1)).testBit (64*i+j) =
      if i < 2*d then (decide (i<d) && decide (j=0))
      else (stripe d r).testBit (64*(i-2*d)+j) := by
  have lt : units d < 2^(64*(2*d)) :=
    Nat.lt_of_lt_of_le (unitsBound d) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [stripe,Nat.testBit_two_pow_mul_add _ lt]
  by_cases q : i < 2*d
  · rw [if_pos (by omega),if_pos q,unitsBit _ _ _ j0]
  · rw [if_neg (by omega),if_neg q,show 64*i+j-64*(2*d) = 64*(i-2*d)+j by omega]

-- Only one bit in each cell can enable a mask.
def Sparse (m : Nat) : Prop :=
  ∀ i j, 0 < j → j < 64 → m.testBit (64*i+j) = false

theorem stripeSparse (d r : Nat) : Sparse (stripe d r) := by
  intro i j pos lt
  induction r generalizing i with
  | zero => simp [stripe]
  | succ r ih =>
    rw [stripeStep _ _ _ _ lt]
    split
    · simp [Nat.ne_of_gt pos]
    · exact ih _

theorem stripePair {d r i : Nat} (hit : (stripe d r).testBit (64*i) = true) :
    i+d < 2*d*r ∧ (stripe d r).testBit (64*(i+d)) = false := by
  induction r generalizing i with
  | zero => simp [stripe] at hit
  | succ r ih =>
    have step (j : Nat) := stripeStep d r j 0 (by decide)
    simp only [Nat.add_zero,decide_true,Bool.and_true] at step
    rw [step] at hit
    rw [step,Nat.mul_succ]
    split at hit
    · have h := of_decide_eq_true hit
      rw [if_pos (by omega),decide_eq_false (by omega)]
      exact ⟨by omega,rfl⟩
    · obtain ⟨lt,miss⟩ := ih hit
      rw [if_neg (by omega),show i+d-2*d = i-2*d+d by omega,miss]
      exact ⟨by omega,rfl⟩

theorem sparseMask {m : Nat} (h : Sparse m) (x : Nat) : Sparse (m &&& x) := by
  intro i j pos lt
  simp [h i j pos lt]

-- Multiplication broadcasts the selected bit into exactly k adjacent digits.
theorem spreadBits {m : Nat} (s : Sparse m) {k : Nat} (le : k ≤ 64)
    (i j : Nat) (lt : j < 64) :
    (m * (2^k-1)).testBit (64*i+j) = (m.testBit (64*i) && decide (j < k)) := by
  induction i generalizing m with
  | zero =>
    have first : m%2^64 = (m.testBit 0).toNat := by
      apply Nat.eq_of_testBit_eq
      intro q
      rw [Nat.testBit_mod_two_pow,Nat.testBit_bool_toNat]
      by_cases z : q = 0
      · subst q; simp
      · by_cases low : q < 64
        · have e := s 0 q (by omega) low
          simp at e
          simp [e,z]
        · simp [z,low]
    have ltMask : 2^k-1 < (2:Nat)^64 := by
      have := Nat.pow_le_pow_right (n:=2) (by decide) le
      omega
    have modBit := Nat.testBit_mod_two_pow (m * (2^k-1)) 64 j
    rw [decide_eq_true lt,Bool.true_and] at modBit
    rw [Nat.mul_zero,Nat.zero_add,← modBit,Nat.mul_mod,first,Nat.mod_eq_of_lt ltMask]
    cases m.testBit 0 with
    | false => simp
    | true =>
      simp only [Bool.toNat_true,Nat.one_mul,Nat.mod_eq_of_lt ltMask,Nat.testBit_two_pow_sub_one,
        Bool.true_and]
  | succ i ih =>
    have bound : m%2^64 < 2 := by
      apply Nat.lt_of_not_ge
      intro h
      obtain ⟨q,hq,bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n:=1) h
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true_iff] at bit
      have qlt := of_decide_eq_true bit.1
      have no := s 0 q hq qlt
      simp only [Nat.mul_zero,Nat.zero_add] at no
      exact Bool.false_ne_true (no.symm.trans bit.2)
    have small : m%2^64 * (2^k-1) < 2^64 := by
      have ple := Nat.pow_le_pow_right (n:=2) (by decide) le
      have cases' : m%2^64=0 ∨ m%2^64=1 := by omega
      rcases cases' with eq|eq <;> rw [eq] <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
    have e : m*(2^k-1) = 2^64 * (m/2^64 * (2^k-1)) + m%2^64 * (2^k-1) := by
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod]
    have tail : Sparse (m/2^64) := by
      intro a b p l
      rw [Nat.testBit_div_two_pow,show 64*a+b+64 = 64*(a+1)+b by omega]
      exact s _ _ p l
    rw [e,Nat.testBit_two_pow_mul_add _ small,if_neg (by omega),
        show 64*(i+1)+j-64=64*i+j by omega,ih tail,Nat.testBit_div_two_pow,Nat.mul_succ]
end T31.Net
