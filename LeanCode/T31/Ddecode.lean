module
public import T31.Dcompute

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Z Cert Cert.Z
noncomputable section

def TableRow (i : ℕ) :=
  reciprocal i + 4*(1/1000)^2/8 ≤ (radius i)⁻¹ ∧
  squared i + 2*(1/1000)^2/8 ≤ radius i ^ 2 ∧
  ∀ j : ℕ, j<24 →
   channel j i + 2 * (amount i j:ℝ) /scale ≤ -2 * Z (j+1) 0 (radius i) ∧
   -(8000000 * (charge i j:ℝ) /scale) + bound (j+1) * (1/1000)^2 / 8 ≤ P2 (j+1) (radius i)

theorem sample_sound {i : ℕ} (hi : i < 1149) (h : sample i = true) : TableRow i := by
  have t := unbind h
  obtain ⟨z,j⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp z
  have l : (get 96 Radq24 i + 50000)*(852+i) ≤ 1000*unit := Nat.le_of_ble_eq_true m
  have g : (get 96 Radq25 i + 25000)*1000000 ≤ (852+i)*(852+i)*unit := Nat.le_of_ble_eq_true n
  have w := Nat.cast_le (α:=ℝ) |>.mpr l
  have v := Nat.cast_le (α:=ℝ) |>.mpr g
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,unit_scale] at w v
  refine ⟨?_,?_,?_⟩
  · rw [← one_div,le_div_iff₀ (by unfold radius;positivity)]
    unfold reciprocal radius
    unfold scale at w ⊢
    linarith only [w]
  · unfold squared radius scale
    unfold scale at v
    linarith only [v]
  intro k hk
  have e := forall_ok j k hk
  obtain ⟨d,p,q,a,b,hd,y,eq1,eq2⟩ := compute_sound (u:=1000) (r:=852+i) (n:=k+1) (f:=dr i k)
    (by decide) (show 852 + i ≤ 2*1000 from Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt_succ hi) 852) (by decide)) (Nat.succ_pos _) e
  have r : (((852+i:ℕ):ℝ)/1000) = radius i := by unfold radius; push_cast; rfl
  rw [Nat.cast_ofNat,r] at eq1 eq2
  obtain ⟨o,f⟩ := Bool.and_eq_true_iff.mp y
  have s : (get 96 (rad k) i + 2 * amount i k) * d + 2 * unit * p ≤
      4 * unit * d + 2 * unit * q := Nat.le_of_ble_eq_true o
  have c : (b * 3072 + Cert.Z.cap (k+1) * d) * unit ≤
     a * 3072 * unit + 3072 * 1000000 * 8000000 * charge i k * d := Nat.le_of_ble_eq_true f
  have S := Nat.cast_le (α:=ℝ) |>.mpr s
  have C := Nat.cast_le (α:=ℝ) |>.mpr c
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,cap_real,unit_scale] at S C
  have D : (0:ℝ)<d := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ D
    unfold channel
    unfold scale at S ⊢
    linarith only [S,eq1]
  apply le_of_mul_le_mul_left _ D
  unfold scale at C ⊢
  linarith only [C,eq2]
end
end T31.One.Lane
