module
public import T31.Select4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

theorem pack_xor {w n : ℕ} {f g : ℕ → ℕ} (a : Fits w n f) (b : Fits w n g) :
    pack w n f ^^^ pack w n g = pack w n (fun i => f i ^^^ g i) := by
  have tight : Tight w n (pack w n f ^^^ pack w n g) := by
    unfold Tight
    rw [← pow_mul]
    exact Nat.xor_lt_two_pow (by rw [pow_mul];exact tight_pack a) (by rw [pow_mul];exact tight_pack b)
  rw [← pack_get tight]
  exact pack_eq fun i hi => by rw [get_xor,get_pack a _ hi,get_pack b _ hi]

theorem flag_select {n : ℕ} {f : ℕ → ℕ} (a : Fits 16 n f) :
    (((rep 168 n <<< 16) &&& ((rep 168 n <<< 16)-pack 168 n f)) >>> 16) =
      flags 168 n (fun i => decide (f i = 0)) := by
  rw [Nat.shiftRight_and_distrib,Nat.shiftLeft_shiftRight,Nat.and_comm,low_bit (by decide : 0<168)]
  apply pack_eq
  intro i hi
  unfold maskbit
  rw [Nat.testBit_shiftRight,add_comm 16,Nat.shiftLeft_eq,rep_mul (by decide : 0<168),
    pack_sub (show ∀ j, j<n → f j ≤ 2^16 from fun j h => (a _ h).le)]
  let k := fun j => 2^16-f j
  have v : Fits 168 n k := by intro j h; unfold k; omega
  have e := get_bit 168 (pack 168 n k) i 16
  rw [get_pack v i hi,decide_eq_true (by decide : 16<168),Bool.true_and] at e
  change flag ((pack 168 n k).testBit (168*i+16)) = _
  rw [← e]
  by_cases t : f i = 0
  · have u : (k i).testBit 16 = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by unfold k;omega) (by unfold k;omega)
    simp [u,t]
  have u : (k i).testBit 16 = false := Bool.eq_false_iff.mpr (fun z =>
    absurd (Nat.ge_two_pow_of_testBit z) (by unfold k;omega))
  simp [u,t]

theorem match_key {n x : ℕ} {f : ℕ → ℕ} (a : Fits 16 n f) (b : x<2^16) :
    selectX (rep 168 n) (pack 168 n f) x = flags 168 n (fun i => decide (f i = x)) := by
  change (((rep 168 n <<< 16) &&& ((rep 168 n <<< 16)-(pack 168 n f ^^^ (rep 168 n*x)))) >>> 16) = _
  rw [rep_mul (by decide : 0<168),pack_xor (fits_to a (by decide : 16≤168))
    (show Fits 168 n (fun _ => x) from fun i h => by dsimp;omega)]
  have k : Fits 16 n (fun i => f i ^^^ x) := fun i h => Nat.xor_lt_two_pow (a _ h) b
  rw [flag_select k]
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

end
end T31.One.Lane
