module
public import T31.ColumnEnd

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section
theorem flag_charge {n : ℕ} {f : ℕ → ℕ} (a : Fits 25 n f) :
    (((rep 128 n <<< 25) &&& ((rep 128 n <<< 25)-pack 128 n f)) >>> 25) =
      flags 128 n (fun i => decide (f i = 0)) := by
  rw [Nat.shiftRight_and_distrib,Nat.shiftLeft_shiftRight,Nat.and_comm,low_bit (by decide : 0<128)]
  apply pack_eq
  intro i hi
  unfold maskbit
  rw [Nat.testBit_shiftRight,add_comm 25,Nat.shiftLeft_eq,rep_mul (by decide : 0<128),
    pack_sub (show ∀ j, j<n → f j ≤ 2^25 from fun j h => (a _ h).le)]
  let k := fun j => 2^25-f j
  have v : Fits 128 n k := by intro j h; unfold k; omega
  have e := get_bit 128 (pack 128 n k) i 25
  rw [get_pack v i hi,decide_eq_true (by decide : 25<128),Bool.true_and] at e
  change flag ((pack 128 n k).testBit (128*i+25)) = _
  rw [← e]
  by_cases t : f i = 0
  · have u : (k i).testBit 25 = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by unfold k;omega) (by unfold k;omega)
    simp [u,t]
  have u : (k i).testBit 25 = false := Bool.eq_false_iff.mpr (fun z =>
    absurd (Nat.ge_two_pow_of_testBit z) (by unfold k;omega))
  simp [u,t]

theorem match_charge {n x : ℕ} {f : ℕ → ℕ} (a : Fits 25 n f) (b : x<2^25) :
    selectK (rep 128 n) (pack 128 n f) x = flags 128 n (fun i => decide (f i = x)) := by
  change (((rep 128 n <<< 25) &&& ((rep 128 n <<< 25)-(pack 128 n f ^^^ (rep 128 n*x)))) >>> 25) = _
  rw [rep_mul (by decide : 0<128),pack_xor (fits_to a (by decide : 25≤128))
    (show Fits 128 n (fun _ => x) from fun i h => by dsimp;omega)]
  have k : Fits 25 n (fun i => f i ^^^ x) := fun i h => Nat.xor_lt_two_pow (a _ h) b
  rw [flag_charge k]
  apply pack_eq
  intro i _
  by_cases h : f i = x
  · simp [h]
  have ne : f i ^^^ x ≠ 0 := by
    intro e
    have := congrArg (· ^^^ x) e
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at this
    exact h this
  simp [ne,h]
theorem cmp128 {n : ℕ} {f g : ℕ → ℕ} (a : Fits 127 n f) (b : Fits 127 n g) :
    (((rep 128 n <<< 127) &&& ((rep 128 n <<< 127)+pack 128 n f-pack 128 n g)) >>> 127) = flags 128 n (cmpF f g) := by
  rw [Nat.shiftRight_and_distrib,Nat.shiftLeft_shiftRight,Nat.and_comm,low_bit (by decide : 0<128)]
  apply pack_eq
  intro i hi
  unfold maskbit
  rw [Nat.testBit_shiftRight,add_comm 127,Nat.shiftLeft_eq,rep_mul (by decide : 0<128),pack_add,pack_sub
    (show ∀ j, j<n → g j ≤ 2^127+f j from fun j h => le_trans (b j h).le (Nat.le_add_right ..))]
  let k := fun j => 2^127+f j-g j
  have v : Fits 128 n k := by
    intro j h
    have := a _ h
    unfold k
    omega
  have e := get_bit 128 (pack 128 n k) i 127
  rw [get_pack v i hi,decide_eq_true (by decide : 127<128),Bool.true_and] at e
  change flag ((pack 128 n k).testBit (128*i+127)) = _
  rw [← e]
  have u := a i hi
  have l := b i hi
  by_cases t : g i ≤ f i
  · have w : (k i).testBit 127 = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by unfold k;omega) (by unfold k;omega)
    simp [w,cmpF,t]
  have w : (k i).testBit 127 = false := Bool.eq_false_iff.mpr (fun z =>
    absurd (Nat.ge_two_pow_of_testBit z) (by unfold k;omega))
  simp [w,cmpF,t]

theorem pack_or {w n : ℕ} {f g : ℕ → ℕ} (a : Fits w n f) (b : Fits w n g) :
    pack w n f ||| pack w n g = pack w n (fun i => f i ||| g i) := by
  have tight : Tight w n (pack w n f ||| pack w n g) := by
    unfold Tight
    rw [← pow_mul]
    exact Nat.or_lt_two_pow (by rw [pow_mul];exact tight_pack a) (by rw [pow_mul];exact tight_pack b)
  rw [← pack_get tight]
  exact pack_eq fun i hi => by rw [get_or,get_pack a _ hi,get_pack b _ hi]

theorem flags_not (n : ℕ) (f : ℕ → Bool) :
    rep 128 n - flags 128 n f = flags 128 n (fun i => !(f i)) := by
  rw [rep_eq (by decide : 0<128),flags,pack_sub (by intro i hi; unfold flag; split <;> decide)]
  apply pack_eq
  intro i _
  cases h : f i <;> simp [h,flag]

theorem max128 {n : ℕ} {x y : ℕ → ℕ} (a : Fits 127 n x) (b : Fits 127 n y) :
    maxPacked (rep 128 n) (pack 128 n x) (pack 128 n y) = pack 128 n (maxF x y) := by
  let l := cmpF x y
  have t := cmp128 a b
  unfold maxPacked
  rw [show forceN = (fun x f => f x) from funext (fun x => funext (force_id x))]
  change (pack 128 n x &&& bits (((rep 128 n <<< 127) &&& ((rep 128 n <<< 127)+pack 128 n x-pack 128 n y)) >>> 127) 128) |||
    (pack 128 n y &&& bits (rep 128 n - (((rep 128 n <<< 127) &&& ((rep 128 n <<< 127)+pack 128 n x-pack 128 n y)) >>> 127)) 128) = _
  rw [t,flags_not,bits_pick le_rfl (fits_to a (by decide : 127≤128)),bits_pick le_rfl (fits_to b (by decide : 127≤128))]
  have m (f : ℕ → ℕ) (A : Fits 127 n f) (g : ℕ → Bool) :
      Fits 128 n (fun i => if g i then f i else 0) := by
    intro i hi
    have := A i hi
    dsimp only
    split <;> omega
  rw [pack_or (m _ a _) (m _ b _)]
  apply pack_eq
  intro i _
  by_cases q : y i ≤ x i
  · simp [maxF,cmpF,q,max_eq_left q]
  simp [maxF,cmpF,q,max_eq_right (le_of_not_ge q)]

end
end T31.One.Lane.Block
