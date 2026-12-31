module
public import T31.ArcBound

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
open Real Speed Face
noncomputable section

theorem speed_angle {z x y : ℝ} {a d u : ℕ} (_hx : x^2 < 1) (_hy : y^2 < 1)
    (hd : 0 < Δ z x y) (hu : z-x*y ≤ ((a:ℝ)-C)/S)
    (pd : 0 < d) (ld : (d:ℝ)/S ≤ √(Δ z x y)) (rd : √(Δ z x y) ≤ ((u:ℝ)+1)/S) :
    (Speed.angle a d u:ℝ)/S ≤ CaseGeometry.angle z x y := by
  have ps := Arc.pos
  have πl : (15707963267:ℕ) ≤ (π/2)*(S:ℝ) := by unfold S; push_cast; linarith only [pi_gt_d20]
  have px : 0 < √(Δ z x y) := sqrt_pos.mpr hd
  rw [angle_arc hd,div_le_iff₀ ps]
  by_cases g : C ≤ a
  · have t := (Arc.atan_bounds (x:=a-C) pd).2
    rw [Nat.cast_sub g] at t
    have q : (z-x*y)/√(Δ z x y) ≤ ((a:ℝ)-C)/d := by
      rw [← div_div_div_cancel_right₀ (a:=(a:ℝ)-C) (b:=(d:ℝ)) ps.ne']
      exact div_le_div₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast g)) ps.le) hu (by positivity) ld
    have l := mul_le_mul_of_nonneg_right (arctan_strictMono.monotone q) ps.le
    simp only [Speed.angle,show Nat.ble C a = true from Nat.ble_eq_true_of_le g,if_true]
    apply sub_down (mul_nonneg (sub_nonneg.mpr (arctan_lt_pi_div_two _).le) ps.le)
    change ((15707963267:ℕ):ℝ) - Speed.atan (a-C) d true ≤ _
    linarith only [l,t,πl]
  have ge := le_of_not_ge g
  have t := (Arc.atan_bounds (x:=C-a) (y:=u+1) (by omega)).1
  rw [Nat.cast_sub ge,Nat.cast_add,Nat.cast_one] at t
  have q : ((C:ℝ)-a)/(u+1) ≤ -(z-x*y)/√(Δ z x y) := by
    have b : ((C:ℝ)-a)/S ≤ -(z-x*y) := by rw [← neg_sub,neg_div]; exact neg_le_neg hu
    have w : 0 ≤ ((C:ℝ)-a)/S := div_nonneg (sub_nonneg.mpr (by exact_mod_cast ge)) ps.le
    have v := div_le_div₀ (w.trans b) b px rd
    rwa [div_div_div_cancel_right₀ ps.ne'] at v
  have l := arctan_strictMono.monotone q
  rw [neg_div,arctan_neg] at l
  have k := mul_le_mul_of_nonneg_right l ps.le
  simp only [Speed.angle,show Nat.ble C a = false from Bool.eq_false_iff.mpr (fun z => g (Nat.le_of_ble_eq_true z)),Bool.false_eq_true,if_false]
  change ((15707963267 + Speed.atan (C-a) (u+1) false:ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  linarith only [k,t,πl]
end
end T31.One
