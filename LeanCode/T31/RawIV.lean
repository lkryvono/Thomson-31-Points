module
public import T31.RawCost

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
structure Ceiled (n : ℕ) (x : ℝ) : Prop where
  up : x ≤ coefR n
  lo : coefR n ≤ x + radix
structure Parts (f : Row) (k : ℕ) (x : ℝ) : Prop where
  plus : Ceiled (f k) (max x 0)
  neg : Ceiled (f (k+1)) (min x 0)
variable {v b p q e a w k n i j l h : ℕ} {x y t s : ℝ} {f : Row}

theorem Ceiled.apply (u : Ceiled n x) (m : ℕ) :
    rdS m*x ≤ rdS m*coefR n + (↑(U-m:ℕ):ℝ)/2^46 := by
  rcases le_total U m with e|e
  · have g : 0 ≤ rdS m := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr e)) scale_pos.le
    rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero,zero_div,add_zero]
    exact mul_le_mul_of_nonneg_left u.up g
  have g : rdS m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr e)) scale_pos.le
  have H := mul_le_mul_of_nonpos_left u.lo g
  rw [mul_add] at H
  have c : rdS m*radix = -((↑(U-m:ℕ):ℝ)/2^46) := by
    unfold rdS radix
    rw [Nat.cast_sub e]
    field_simp [scale_pos.ne']
    ring
  rw [c] at H
  linarith only [H]

theorem iv_real (l h : ℕ) (f : Row) (k : ℕ) :
    rdS h*coefR (f k) + (↑(U-h:ℕ):ℝ)/2^46 +
    (rdS l*coefR (f (k+1)) + (↑(U-l:ℕ):ℝ)/2^46) ≤ feeR (ivG 1 f k l h) 1 := by
  let a := 1*bulk+h*f k+l*f (k+1)+(2*U*ctr+(U-h)+(U-l))*1
  let b := U*(f k+f (k+1))+((l+h)*ctr)*1
  apply le_trans (b:=(↑a-(b:ℝ)-↑bulk)/2^46)
  · apply le_of_eq
    unfold rdS coefR radix a b
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    field_simp [scale_pos.ne']
    ring
  change _ ≤ feeR (a-b) 1
  unfold feeR
  rw [Nat.cast_one,one_mul]
  exact div_le_div_of_nonneg_right (sub_le_sub (sub_up ..) le_rfl) (by positivity)

theorem Parts.iv (p : Parts f k x) (a : rdS l ≤ t) (b : t ≤ rdS h) :
    AtFee (ivG 1 f k l h) 1 (t*x) := by
  have u := mul_le_mul_of_nonneg_right b (le_max_right x 0)
  have w := mul_le_mul_of_nonpos_right a (min_le_right x 0)
  have e : t*x = t*max x 0+t*min x 0 := by rw [← mul_add,max_add_min,add_zero]
  rw [e]
  exact le_trans (add_le_add (u.trans (p.plus.apply h)) (w.trans (p.neg.apply l))) (iv_real ..)

end
end T31.One.Lane.Fix
