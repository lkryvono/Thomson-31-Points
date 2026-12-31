module
public import T31.Bit4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def flag (b : Bool) : ℕ := if b then 1 else 0
def flags (w n : ℕ) (b : ℕ → Bool) := pack w n fun i => flag (b i)
def maskbit (x w i : ℕ) := x.testBit (w*i)

theorem flag_fits {w : ℕ} (p : 0<w) (n : ℕ) (b : ℕ → Bool) : Fits w n (fun i => flag (b i)) := by
  intro i _
  have := Nat.one_lt_two_pow p.ne'
  unfold flag
  dsimp only
  split <;> omega

theorem maskk (x i w : ℕ) (p : 0<w) : get w x i &&& 1 = flag (maskbit x w i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,get_bit]
  by_cases z : k=0
  · subst k
    cases h : x.testBit (w*i) <;> simp [flag,maskbit,p,h]
  have f : Nat.testBit 1 k = false := Bool.eq_false_iff.mpr (fun e => (Nat.one_lt_two_pow z).not_ge (Nat.ge_two_pow_of_testBit e))
  cases h : x.testBit (w*i) <;> simp [flag,maskbit,f,h]

theorem low_bit {w : ℕ} (hw : 0<w) (x n : ℕ) :
    x &&& rep w n = flags w n (maskbit x w) := by
  have tight : Tight w n (x &&& rep w n) := by
    rw [rep_eq hw]
    apply lt_of_le_of_lt Nat.and_le_right
    exact tight_pack (fun i _ => Nat.one_lt_two_pow hw.ne')
  rw [← pack_get tight]
  apply pack_eq
  intro i hi
  rw [get_and,rep_eq hw,get_pack (show Fits w n (fun _ => 1) from fun _ _ => Nat.one_lt_two_pow hw.ne') _ hi]
  exact maskk x i w hw

theorem masked {w k : ℕ} (a : k ≤ w) (b : ℕ → Bool) (n : ℕ) :
    bits (flags w n b) k = pack w n (fun i => if b i then 2^k-1 else 0) := by
  rw [bits_formula,flags,pack_mul]
  apply pack_eq
  intro i _
  simp [flag]

theorem mask_size {w k : ℕ} (a : k ≤ w) (b : ℕ → Bool) (n : ℕ) :
    Fits w n (fun i => if b i then 2^k-1 else 0) := by
  intro i _
  have := Nat.pow_le_pow_right (by decide : 0 < 2) a
  have : 0 < 2^k := by positivity
  dsimp only
  split <;> omega

theorem mask_at {w k : ℕ} (a : k ≤ w) (b : ℕ → Bool) (n i : ℕ) :
    get w (bits (flags w n b) k) i = if i<n ∧ b i then 2^k-1 else 0 := by
  rw [masked a]
  by_cases h : i<n
  · rw [get_pack (mask_size a b n) _ h];simp [h]
  rw [get_none (tight_pack (mask_size a b n)) i (by omega)]
  simp [h]

theorem bits_pick {w n k : ℕ} {f : ℕ → ℕ} (a : k ≤ w) (z : Fits k n f) (b : ℕ → Bool) :
    pack w n f &&& bits (flags w n b) k = pack w n (fun i => if b i then f i else 0) := by
  rw [masked a,pack_and (fits_to z a) (mask_size a b n)]
  refine pack_eq fun i h => ?_
  cases e : b i <;> simp [Nat.and_two_pow_sub_one_of_lt_two_pow (z i h)]

theorem word_mask {w : ℕ} (a : 0<w) (n k : ℕ) :
    bits (rep w n) k = pack w n (fun _ => 2^k-1) := by
  rw [bits_formula,rep_mul a]

end
end T31.One.Lane
