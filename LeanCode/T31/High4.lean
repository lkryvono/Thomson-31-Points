module
public import T31.Select4
public import T31.RadPack

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

abbrev cmpF (f g : ℕ → ℕ) (i : ℕ) := decide (g i ≤ f i)

theorem high_exp {n : ℕ} {f g : ℕ → ℕ} (a : Fits 164 n f) (b : Fits 164 n g) :
    high4 (rep 168 n) (pack 168 n f) (pack 168 n g) = flags 168 n (cmpF f g) := by
  change (((rep 168 n <<< 164) &&& ((rep 168 n <<< 164)+pack 168 n f-pack 168 n g)) >>> 164) = _
  rw [Nat.shiftRight_and_distrib,Nat.shiftLeft_shiftRight,Nat.and_comm,low_bit (by decide : 0<168)]
  apply pack_eq
  intro i hi
  unfold maskbit
  rw [Nat.testBit_shiftRight,add_comm 164,Nat.shiftLeft_eq,rep_mul (by decide : 0<168),pack_add,pack_sub
    (show ∀ j, j<n → g j ≤ 2^164+f j from fun j h => le_trans (b j h).le (Nat.le_add_right ..))]
  let k := fun j => 2^164+f j-g j
  have v : Fits 168 n k := by
    intro j h
    have := a _ h
    unfold k
    omega
  have e := get_bit 168 (pack 168 n k) i 164
  rw [get_pack v i hi,decide_eq_true (by decide : 164<168),Bool.true_and] at e
  change flag ((pack 168 n k).testBit (168*i+164)) = _
  rw [← e]
  have u := a i hi
  have l := b i hi
  by_cases t : g i ≤ f i
  · have w : (k i).testBit 164 = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by unfold k;omega) (by unfold k;omega)
    simp [w,cmpF,t]
  have w : (k i).testBit 164 = false := Bool.eq_false_iff.mpr (fun z =>
    absurd (Nat.ge_two_pow_of_testBit z) (by unfold k;omega))
  simp [w,cmpF,t]

theorem high_pass {n : ℕ} {f g : ℕ → ℕ} (a : Fits 164 n f) (b : Fits 164 n g)
    (test : high4 (rep 168 n) (pack 168 n f) (pack 168 n g) = rep 168 n)
    (i : ℕ) (h : i<n) : g i ≤ f i := by
  rw [high_exp a b,flags,rep_eq (by decide : 0<168)] at test
  have e := congrArg (fun x => get 168 x i) test
  rw [get_pack (flag_fits (by decide : 0<168) _ _) _ h,get_pack
    (show Fits 168 n (fun _ => 1) from fun _ _ => show (1:ℕ) < 2^168 by decide) i h] at e
  by_contra! p
  simp [flag,cmpF,p.not_ge] at e

theorem bit_fold (x : ℕ) (k : ℕ) :
    (∑ j ∈ Finset.range k, flag (x.testBit j) * 2^j) = x % 2^k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,pow_succ,Nat.mod_mul]
    have f : flag (x.testBit k) = x/2^k%2 := by
      rw [Nat.testBit_eq_decide_div_mod_eq,flag]
      have := Nat.mod_lt (x/2^k) (by decide : 0 < 2)
      split <;> simp_all <;> omega
    rw [f,mul_comm (x/2^k%2)]

theorem times_exp {n : ℕ} {f g : ℕ → ℕ} (small : Fits 36 n f) (wide : Fits 64 n g) :
    times36 (rep 168 n) (pack 168 n f) (pack 168 n g) = pack 168 n (fun i => f i*g i) := by
  let H := fun j i => flag ((f i).testBit j) * 2^j * g i
  have e (j) (hj : j ∈ Finset.range 36) :
      ((pack 168 n g &&& bits ((pack 168 n f >>> j) &&& rep 168 n) 64) <<< j) =
        pack 168 n (H j) := by
    rw [low_bit (by decide : 0<168),bits_pick (by decide : 64≤168) wide,Nat.shiftLeft_eq,pack_mul]
    apply pack_eq
    intro i hi
    have t := get_bit 168 (pack 168 n f) i j
    rw [get_pack (fits_to small (by decide : 36≤168)) i hi,decide_eq_true
      (show j < 168 from lt_trans (Finset.mem_range.mp hj) (by decide)),Bool.true_and] at t
    rw [maskbit,Nat.testBit_shiftRight,add_comm,← t]
    cases z : (f i).testBit j <;> simp [H,flag,z] <;> ring
  unfold times36
  rw [sigma_range]
  refine Eq.trans (Finset.sum_congr rfl e) ?_
  rw [pack_sum]
  apply pack_eq
  intro i hi
  unfold H
  rw [← Finset.sum_mul,bit_fold,Nat.mod_eq_of_lt (small i hi)]
end
end T31.One.Lane
