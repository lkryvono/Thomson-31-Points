module
public import T31.CAP.Core.PackedLemmas
public import T31.Edge

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open CAP
noncomputable section

theorem slot_bit (w x i k : ℕ) :
    (slot w x i).testBit k = (decide (k<w) && x.testBit (w*i+k)) := by
  change (((x >>> (w*i)) &&& mask w).testBit k) = _
  rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem slot_and (w x y i : ℕ) : slot w (x &&& y) i = slot w x i &&& slot w y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [slot_bit,Nat.testBit_and]
  cases decide (k<w) <;> simp
theorem slot_xor (w x y i : ℕ) : slot w (x ^^^ y) i = slot w x i ^^^ slot w y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [slot_bit,Nat.testBit_xor]
  cases decide (k<w) <;> simp

theorem packXor {w n : ℕ} (f g : ℕ → ℕ)
    (hf : ∀ i<n, f i < 2^w) (hg : ∀ i<n, g i < 2^w) :
    packSum w n f ^^^ packSum w n g = packSum w n (fun i => f i ^^^ g i) := by
  rw [← packSum_slot w n (_ ^^^ _) (Nat.xor_lt_two_pow (packSum_lt w n f hf) (packSum_lt w n g hg))]
  apply packSum_congr
  intro i hi
  rw [slot_xor,slot_packSum _ _ _ hf _ hi,slot_packSum _ _ _ hg _ hi]

def cut (x b w : ℕ) := (x >>> b) % 2^w

theorem cut_lt (x b w : ℕ) : cut x b w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem slice_bit (x b w k : ℕ) :
    (cut x b w).testBit k = (decide (k<w) && x.testBit (b+k)) := by
  rw [cut,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem slot_shift (d n b w x : ℕ) (h : b+w ≤ d) (i : ℕ) (hi : i < n) :
    slot d ((x >>> b) &&& packSum d n (fun _ => 2^w-1)) i = cut (slot d x i) b w := by
  have sm : 2^w-1 < 2^d :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [slot_and,slot_packSum _ _ _ (fun _ _ => sm) _ hi,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [slice_bit,Nat.testBit_mod_two_pow,slot_bit,Nat.testBit_shiftRight]
  by_cases hk : k < w
  · have a : k < d := by omega
    have e : b+k < d := by omega
    simp [hk,a,e,show b+(d*i+k) = d*i+(b+k) by omega]
  · simp [hk]

theorem column {n d b w : ℕ} (x : ℕ) (h : b+w ≤ d) :
    (x >>> b) &&& packSum d n (fun _ => 2^w-1) =
      packSum d n (fun i => cut (slot d x i) b w) := by
  have sm : 2^w-1 < 2^d :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← packSum_slot d n (_ &&& _) (Nat.and_le_right.trans_lt
    (packSum_lt d n _ (fun _ _ => sm)))]
  exact packSum_congr _ _ (slot_shift d n b w x h)

theorem col {n b w : ℕ} (x : ℕ) (h : b+w ≤ 96) :
    Speed.F.col n x b w = packSum 96 n (fun i => cut (slot 96 x i) b w) := by
  change (x >>> b) &&& (ones 96 n * mask w) = _
  rw [ones_eq _ _ (by decide),mask_eq,mul_comm,← packSum_const]
  exact column x h

theorem at64_lt (x j : ℕ) : Speed.at64 x j < 2^64 := slot_lt 64 x j

end
end T31.Lanes
