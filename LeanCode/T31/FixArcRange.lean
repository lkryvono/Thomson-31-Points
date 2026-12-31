module
public import T31.FixArcSeries
public import T31.FixJet

@[expose] public section
namespace T31.One.Lane.Fix
open Cert Face Real
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {a b : ℕ}

theorem ratio_iv (q : 0 < b) (p : 2*a ≤ b) :
    E (iv (a*unit/b) ((a*unit+b-1)/b)) ((a:ℝ)/b) 1 := by
  have t := (Nat.cast_pos (α:=ℝ)).mpr q
  refine E.iv _ _ ?_ ?_ ?_
  · rw [div_le_div_iff₀ scale_pos t]
    have w := floor_le (a*unit) b
    rwa [Nat.cast_mul,unit_cast] at w
  · rw [div_le_div_iff₀ t scale_pos]
    have w := le_ceil (a*unit) b q
    rwa [Nat.cast_mul,unit_cast,show a*unit+(b-1) = a*unit+b-1 by omega] at w
  rw [Nat.cast_one,abs_of_nonneg (by positivity),div_le_one t]
  exact_mod_cast (show a ≤ b by omega)

theorem small_arc (q : 0 < b) (p : 2*a ≤ b) :
    E (smallArg a b) (arctan ((a:ℝ)/b)) 21 := by
  have t := (Nat.cast_pos (α:=ℝ)).mpr q
  have s : (a:ℝ)/b ≤ 1/2 := by
    rw [div_le_iff₀ t]
    have e : (2:ℝ)*a ≤ b := by exact_mod_cast p
    linarith
  have r := ratio_iv q p
  have h := series (a:=iv (a*unit/b) ((a*unit+b-1)/b)) (by positivity) s r.sq 10 0 rfl (by rw [show 4*0+1=1 by decide,pow_one]; exact r)
  rw [poly,sub_zero] at h
  exact h

theorem half_pi : E halfPi (π/2) 4 := by
  have u : E (iv 314159265358 314159265359) π 4 := by
    apply E.iv
    · norm_num [scale]; linarith only [pi_gt_d20]
    · norm_num [scale]; linarith only [pi_lt_d20]
    rw [abs_of_pos pi_pos]
    norm_num
    linarith only [pi_lt_d20]
  exact u.half

theorem quarter_arc (q : 0 < b) (p : a ≤ b) :
    E (quarterArg a b) (arctan ((a:ℝ)/b)) 25 := by
  unfold quarterArg
  by_cases e : 2*a ≤ b
  · rw [show Nat.ble (Nat.mul 2 a) b = true from Nat.ble_eq_true_of_le e]
    exact (small_arc q e).weaken (by decide)
  rw [show Nat.ble (Nat.mul 2 a) b = false from Bool.eq_false_iff.mpr (fun z => e (Nat.le_of_ble_eq_true z)),cond_false]
  have v := small_arc (show 0<a+b by omega) (show 2*(b-a) ≤ a+b by omega)
  rw [Nat.cast_add,Nat.cast_sub p] at v
  have c := half_pi.half.sub v
  rw [show π/2/2=π/4 by ring,← half_arc (by positivity) (by positivity) (by exact_mod_cast p)] at c
  exact c

theorem atan_arc (q : 0 < b) (a : ℕ) :
    E (atanR a b) (arctan ((a:ℝ)/b)) 29 := by
  unfold atanR
  by_cases e : a ≤ b
  · rw [Nat.ble_eq_true_of_le e,cond_true]
    exact (quarter_arc q e).weaken (by decide)
  rw [show Nat.ble a b = false from Bool.eq_false_iff.mpr (fun z => e (Nat.le_of_ble_eq_true z)),cond_false]
  have f : 0 < a := by omega
  rw [show arctan ((a:ℝ)/b) = π/2 - arctan ((b:ℝ)/a) by
    rw [← arctan_inv_of_pos (by positivity : 0 < (b:ℝ)/a),inv_div]]
  exact half_pi.sub (quarter_arc f (by omega))
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
