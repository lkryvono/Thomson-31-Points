module
public import T31.Tag13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Words Speed
noncomputable section

def excess (u W : ℕ) : ℤ := max 0 (|1000*(u:ℤ)-get W 0|-get W 1)
def allowed (i j k : Tag) (W : ℕ) :=
  Nat.ble Speed.C (at64 W 0) && Nat.ble Speed.C (at64 W 1) && Nat.ble Speed.C (at64 W 2) &&
  decide (excess i.coeff W + excess j.coeff W + excess k.coeff W ≤ get W 2)

theorem realTick (W k : ℕ) : (get W k:ℝ) = Fix.v (at64 W k)*Fix.sc := by
  rw [Fix.v_cast,get,value,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
theorem dec_pos {k : ℤ} (h : 0 ≤ k) : 0 ≤ dec k := div_nonneg (by exact_mod_cast h) P16.pos.le

theorem beyond (u W : ℕ) :
    |(u:ℝ)/10000000 - Fix.v (at64 W 0)| ≤ Fix.v (at64 W 1)+dec (excess u W) := by
  apply le_of_mul_le_mul_right _ Fix.pos
  have t : |(1000:ℤ)*u-get W 0| ≤ get W 1 + excess u W := by
    unfold excess; omega
  have z : |(1000:ℝ)*u-(get W 0:ℝ)| ≤ (get W 1:ℝ) + (excess u W:ℝ) := by exact_mod_cast t
  rw [realTick,realTick] at z
  rw [add_mul,← abs_of_pos Fix.pos,← abs_mul, sub_mul,abs_of_pos Fix.pos]
  have e : dec (excess u W) * Fix.sc = (excess u W:ℝ) := div_mul_cancel₀ _ P16.pos.ne'
  rw [e,show (u:ℝ)/10000000 * Fix.sc = 1000*u by unfold Fix.sc;ring]
  exact z

variable {i j k : Tag} {W : ℕ}
theorem allowed_ok (h : allowed i j k W = true) (T : Outer.Table) (L : Radius) :
    Fix.G13.Shift (i.branch T L) (j.branch T L) (k.branch T L) W := by
  simp only [allowed,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at h
  have z (x : ℕ) := dec_pos (show 0 ≤ excess x W from le_max_left ..)
  refine ⟨Fix.nonneg h.1.1.1,Fix.nonneg h.1.1.2,Fix.nonneg h.1.2,_,_,_,z i.coeff,z j.coeff,z k.coeff,
    ?_,beyond ..,beyond ..,beyond ..⟩
  rw [← real_get,dec,dec,dec,dec,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.2) P16.pos.le
end
end T31.Axes
