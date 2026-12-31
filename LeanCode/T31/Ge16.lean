module
public import T31.Mask16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open CAP Speed
noncomputable section

def flag (i x : ℕ) := x.testBit (96*i+95) = true
theorem flag_and (i x y : ℕ) : flag i (Nat.land x y) ↔ flag i x ∧ flag i y := by
  change (x &&& y).testBit _ = true ↔ _
  rw [Nat.testBit_and,Bool.and_eq_true]
  rfl
theorem packed_flag {n i : ℕ} {f : ℕ → ℕ} (h : i<n) (hf : ∀ i<n, f i < 2^96) :
    flag i (packSum 96 n f) ↔ 2^95 ≤ f i := by
  have b := slot_bit 96 (packSum 96 n f) i 95
  rw [slot_packSum _ _ _ hf _ h] at b
  simp only [show (95:ℕ)<96 by decide,decide_true,Bool.true_and] at b
  rw [flag,← b,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have z := hf i h
  norm_num at z ⊢
  omega

theorem high_eq (n : ℕ) : F.high n = packSum 96 n (fun _ => 2^95) := by
  change F.ones n <<< 95 = _
  rw [Nat.shiftLeft_eq,times_ones]
theorem flag_high {i n : ℕ} (h : i<n) : flag i (F.high n) := by
  rw [high_eq,packed_flag h (fun _ _ => by decide)]
theorem flag_ge {i n x y : ℕ} {f g : ℕ → ℕ}
    (a : x = packSum 96 n f) (b : y = packSum 96 n g)
    (hf : ∀ j<n, f j < 2^95) (hg : ∀ j<n, g j < 2^95) (h : i<n) :
    flag i (F.ge n x y) ↔ g i ≤ f i := by
  subst x y
  rw [F.ge,flag_and,and_iff_right (flag_high h)]
  change flag i (F.high n + packSum 96 n f - packSum 96 n g) ↔ _
  rw [high_eq,← packSum_add,packSum_sub _ _ _ _ (fun j hj => (hg j hj).le.trans (Nat.le_add_right ..))]
  rw [packed_flag h (fun j hj => by have := hf j hj; norm_num at this ⊢; omega)]
  have l := hg i h
  omega

theorem flag_miss {i n x : ℕ} (h : i<n) :
    flag i (Nat.xor (F.high n) x) ↔ ¬ flag i x := by
  have t := flag_high h
  unfold flag at *
  change (F.high n ^^^ x).testBit _ = true ↔ _
  rw [Nat.testBit_xor,t]
  cases x.testBit _ <;> decide
end
end T31.Lanes
