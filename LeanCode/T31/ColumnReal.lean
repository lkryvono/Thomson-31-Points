module
public import T31.ColumnGrid

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def rdS (w : ℕ) := ((w:ℝ) - U)/scale
def measuredP (w : ℕ) := (w:ℝ)/scale

theorem unit_cast : (unit:ℝ) = scale := by unfold unit scale;norm_num

theorem mul_shift {a w l h : ℕ} {t v : ℝ} (m : rdS w ≤ v) (pos : 0 ≤ t)
    (lo : measuredP l ≤ t) (hi : t ≤ measuredP h) :
    (a:ℝ) - scale^2*v*t ≤ signedTerm a w l h := by
  have uu := mul_le_mul_of_nonneg_right m pos
  have b : ((w:ℝ)-U)*scale*t ≤ scale^2*v*t := by
    unfold rdS at uu
    rw [← mul_div_right_comm,div_le_iff₀ scale_pos] at uu
    linarith only [mul_le_mul_of_nonneg_right uu scale_pos.le]
  have low := (div_le_iff₀ scale_pos).mp lo
  have high := (le_div_iff₀ scale_pos).mp hi
  change _ ≤ (↑(a+(U-w)*h-(w-U)*l):ℝ)
  have f : (↑(a+(U-w)*h):ℝ) ≤ ↑(a+(U-w)*h-(w-U)*l) + (↑((w-U)*l):ℝ) :=
    by exact_mod_cast (show a+(U-w)*h ≤ a+(U-w)*h-(w-U)*l+(w-U)*l by omega)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at f
  rcases le_total U w with s|s
  · rw [Nat.sub_eq_zero_of_le s,Nat.cast_zero,Nat.cast_sub s] at f
    rw [Nat.sub_eq_zero_of_le s]
    have d := sub_nonneg.mpr (Nat.cast_le.mpr s : (U:ℝ)≤w)
    linarith only [b,f,mul_le_mul_of_nonneg_right low d]
  rw [Nat.sub_eq_zero_of_le s,Nat.cast_zero,Nat.cast_sub s] at f
  rw [Nat.sub_eq_zero_of_le s]
  have d := sub_nonneg.mpr (Nat.cast_le.mpr s : (w:ℝ)≤U)
  linarith only [b,f,mul_le_mul_of_nonneg_right high d]

theorem sub_up (u v : ℕ) : (u:ℝ) - v ≤ (↑(u-v):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show u ≤ u-v+v by omega)

theorem base_shift {p z y : ℕ} {a w t : ℝ} (m : rdS (at56 p 0) ≤ a)
    (lo : measuredP (at56 p 1) ≤ w) (hi : w ≤ measuredP (at56 p 2))
    (ang : t ≤ measuredP z - measuredP y) :
    (ctr:ℝ)*scale - scale^2 * (a-w*t) ≤ baseN p z y := by
  have low := (div_le_iff₀ scale_pos).mp lo
  have high := (le_div_iff₀ scale_pos).mp hi
  have wp := (div_nonneg (Nat.cast_nonneg _) scale_pos.le).trans lo
  have h := (div_le_iff₀ scale_pos).mp m
  unfold measuredP at ang
  rw [← sub_div,le_div_iff₀ scale_pos] at ang
  unfold baseN
  apply le_trans _ (sub_up ..)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,unit_cast]
  have c := sub_up (ctr+U) (at56 p 0)
  rw [Nat.cast_add] at c
  linarith only [mul_le_mul_of_nonneg_left h scale_pos.le,mul_le_mul_of_nonneg_right c scale_pos.le,
    mul_le_mul_of_nonneg_right ang (mul_nonneg wp scale_pos.le),
    mul_le_mul_of_nonneg_left low (Nat.cast_nonneg y),mul_le_mul_of_nonneg_left high (Nat.cast_nonneg z)]

end
end T31.One.Lane
