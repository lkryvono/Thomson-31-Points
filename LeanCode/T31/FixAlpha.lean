module
public import T31.FixArcRange
public import T31.FixShape

@[expose] public section
namespace T31.One.Lane.Fix
open Cert Face Real
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem strip_big {m : ℕ} {x z : ℝ} (p : 0 ≤ z) (l : val m ≤ x) (h : x ≤ z) :
    (↑(m-big):ℝ)/scale ≤ z := by
  rw [div_le_iff₀ scale_pos]
  exact sub_lo (mul_nonneg p scale_pos.le) ((div_le_iff₀ scale_pos).mp (l.trans h))

theorem alpha_lower {D : I} {z x y : ℝ} {a : ℕ}
    (hd : 0 < Δ z x y) (hu : z-x*y ≤ val a) (pd : big < D.l)
    (enc : Enc D (√(Δ z x y))) :
    (Cert.alpha a D:ℝ)/scale ≤ CaseGeometry.angle z x y := by
  have p := Real.sqrt_pos.mpr hd
  rw [angle_arc hd]
  have s := sub_nonneg.mpr (arctan_lt_pi_div_two ((z-x*y)/√(Δ z x y))).le
  unfold Cert.alpha
  by_cases e : big ≤ a
  · rw [Nat.ble_eq_true_of_le e,cond_true]
    have w := half_pi.sub (atan_arc (Nat.sub_pos_of_lt pd) (a-big))
    have l := enc.lo
    rw [val_raw pd.le] at l
    rw [val_raw e] at hu
    have d : 0 < ((D.l-big:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt pd)
    have h : (z-x*y)/√(Δ z x y) ≤ ((a-big:ℕ):ℝ)/((D.l-big:ℕ):ℝ) := by
      rw [← div_div_div_cancel_right₀ (a:=((a-big:ℕ):ℝ)) (b:=((D.l-big:ℕ):ℝ)) scale_pos.ne']
      exact div_le_div₀ (div_nonneg (Nat.cast_nonneg _) scale_pos.le) hu (div_pos d scale_pos) l
    exact strip_big s w.lo (sub_le_sub_left (arctan_strictMono.monotone h) _)
  rw [show Nat.ble big a = false from Bool.eq_false_iff.mpr (fun z => e (Nat.le_of_ble_eq_true z)),cond_false]
  have dh := pd.trans_le (val_le (enc.lo.trans enc.hi))
  have w := half_pi.add (atan_arc (Nat.sub_pos_of_lt dh) (big-a))
  have r := enc.hi
  rw [val_raw dh.le] at r
  have h : ((big-a:ℕ):ℝ)/((D.h-big:ℕ):ℝ) ≤ -(z-x*y)/√(Δ z x y) := by
    rw [← div_div_div_cancel_right₀ (a:=((big-a:ℕ):ℝ)) (b:=((D.h-big:ℕ):ℝ)) scale_pos.ne']
    have nw : (↑(big-a):ℝ)/scale ≤ -(z-x*y) := by
      rw [Nat.cast_sub (le_of_not_ge e),← neg_sub (a:ℝ) (big:ℝ),neg_div]
      exact neg_le_neg hu
    exact div_le_div₀ ((div_nonneg (Nat.cast_nonneg _) scale_pos.le).trans nw) nw p r
  have v := arctan_strictMono.monotone h
  rw [neg_div,arctan_neg] at v
  exact strip_big s w.lo (by linarith only [v])

theorem alpha_cof {D : I} {a b c : SideBox} {r u v : ℝ}
    (x : Side a r) (y : Side b u) (z : Side c v) (hd : 0 < Lane.gram r u v)
    (pd : big < D.l) (enc : Enc D (detR r u v)) :
    measuredP (Cert.alpha (cof a b c).h D) ≤ (angOwn u v).v r :=
  alpha_lower hd (cof_box x y z).hi pd enc
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
