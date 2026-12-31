module
public import T31.BreakPaid
public import T31.Guard4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
def radix : ℝ := scale/2^46
def coefR (n : ℕ) := ((n:ℝ)-ctr)*radix
def feeR (x b : ℕ) := ((x:ℝ) - (b:ℝ)*bulk)/2^46
def chargeR (v x : ℕ) := ((v:ℝ) - (x:ℝ)*ctr)/2^46
structure Encl (f : Row) (k : ℕ) (x : ℝ) : Prop where
  up : x ≤ coefR (f k)
  low : -x ≤ coefR (f (k+1))
def IsCost (v b : ℕ) (x : ℝ) := x ≤ chargeR v b
def AtFee (n b : ℕ) (x : ℝ) := x ≤ feeR n b
variable {v b p q e a w k n i j : ℕ} {x y t s : ℝ} {f : Row}

theorem IsCost.add (h : IsCost v b x) (g : IsCost p q y) : IsCost (v+p) (b+q) (x+y) := by
  apply le_trans (add_le_add h g)
  unfold chargeR
  rw [Nat.cast_add,Nat.cast_add];exact le_of_eq (by ring)
theorem IsCost.done (h : IsCost v b x) : AtFee (unbiased 1 b v) 1 x := by
  apply le_trans h
  have P := sub_up bulk (b*ctr)
  change chargeR v b ≤ feeR (v+(bulk-b*ctr)*1) 1
  unfold chargeR feeR
  rw [Nat.cast_mul] at P
  rw [mul_one,Nat.cast_add,Nat.cast_one,div_le_div_iff_of_pos_right (by positivity : 0<(2:ℝ)^46)]
  linarith only [P]

theorem AtFee.add (h : AtFee v b x) (g : AtFee p q y) : AtFee (v+p) (b+q) (x+y) := by
  apply le_trans (add_le_add h g)
  unfold feeR
  rw [Nat.cast_add,Nat.cast_add];exact le_of_eq (by ring)

theorem AtFee.max (h : AtFee v b x) (g : AtFee p b y) : AtFee (max v p) b (max x y) := by

  have mono {x y : ℕ} (a : x≤y) : feeR x b ≤ feeR y b :=
    div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr a) le_rfl) (by positivity)
  exact max_le (le_trans h (mono (le_max_left ..))) (le_trans g (mono (le_max_right ..)))

theorem AtFee.mono (h : AtFee v b x) (u : t≤x) : AtFee v b t := le_trans u h

theorem coeff_mul (w v : ℕ) : measuredP w*coefR v = chargeR (w*v) w := by
  unfold measuredP coefR chargeR radix
  rw [Nat.cast_mul]
  field_simp [scale_pos.ne']

theorem IsCost.pos (h : x≤coefR v) (w : ℕ) : IsCost (w*v) w (measuredP w*x) := by
  rw [IsCost,← coeff_mul]
  exact mul_le_mul_of_nonneg_left h (div_nonneg (Nat.cast_nonneg _) scale_pos.le)

theorem Encl.prod (u : Encl f k x) (w b : ℕ) :
    IsCost (pmul f k w b) (diff w b) ((measuredP w-measuredP b)*x) := by
  unfold pmul diff
  rcases le_or_gt b w with e|e'
  · rw [Nat.ble_eq.mpr e,Bool.cond_true]
    change IsCost (f k*(w-b)) (w-b+(b-w)) _
    rw [Nat.mul_comm,Nat.sub_eq_zero_of_le e,add_zero]
    simpa only [measuredP,Nat.cast_sub e,sub_div] using IsCost.pos u.up (w-b)
  have e := e'.le
  have f0 : measuredP w-measuredP b = -measuredP (b-w) := by
    rw [measuredP,measuredP,measuredP,Nat.cast_sub e,sub_div];ring
  rw [show Nat.ble b w=false from Bool.eq_false_iff.mpr (fun z => e'.not_ge (Nat.le_of_ble_eq_true z)),Bool.cond_false]
  change IsCost (f (k+1)*(b-w)) (w-b+(b-w)) _
  rw [Nat.mul_comm,Nat.sub_eq_zero_of_le e,zero_add,f0,neg_mul,← mul_neg]
  exact IsCost.pos u.low _

end
end T31.One.Lane.Fix
