module
public import T31.Wave4
public import T31.PinMain

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Z
variable {x y h n r m s : ℕ}

theorem dual_ok (p : 0<n) (hr : r ≤ 2*unit)
    (test : Cert.Z.compute unit r n (Wave.two x y h n) = true) :
    Z n 0 (measuredP r) ≤ ((x:ℝ)-L)/scale ∧
    -(((y:ℝ)-L)/scale) + bound n * (measuredP h)^2 / 8 ≤ P2 n (measuredP r) := by
  obtain ⟨d,a,b,c,f,hd,g,v,w⟩ := compute_sound (by decide : 0<unit) hr p test
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp g
  have t : a*unit+L*d ≤ b*unit+x*d := Nat.le_of_ble_eq_true l
  have j : (f+L*d*unit)*3072 + Cert.Z.cap n*d*h*h ≤ (c+y*d*unit)*3072 :=
    Nat.le_of_ble_eq_true u
  have e := Nat.cast_le (α:=ℝ) |>.mpr t
  have k := Nat.cast_le (α:=ℝ) |>.mpr j
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,cap_real,unit_cast] at e k
  rw [unit_cast] at v w
  have D : (0:ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · apply le_of_mul_le_mul_left _ D
    unfold measuredP
    unfold scale at e v ⊢
    linarith only [e,v]
  apply le_of_mul_le_mul_left _ D
  unfold measuredP
  unfold scale at k w ⊢
  linarith only [k,w]

structure PolyRow (m s h : ℕ) : Prop where
  pm : Balanced m
  ps : Balanced s
  eval : ∀ i, i<24 →
     Z (i+1) 0 (measuredP (at40 m 0)) ≤ channel104 m i ∧
     -(channel104 s i) + bound (i+1) * (measuredP h)^2 / 8 ≤ P2 (i+1) (measuredP (at40 m 0))

theorem clamp_ok (a : Wave.clamp x = true) : x ≤ L+rB ∧ L ≤ x+rB := by
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp a
  exact ⟨Nat.le_of_ble_eq_true l,Nat.le_of_ble_eq_true u⟩

theorem leg_ok (hr : r ≤ 2*unit) {i : ℕ} (u : Wave.leg x y h r i = true) :
    (fieldP x i ≤ L+rB ∧ L ≤ fieldP x i + rB) ∧ (fieldP y i ≤ L+rB ∧ L ≤ fieldP y i + rB) ∧
    Z (i+1) 0 (measuredP r) ≤ ((fieldP x i:ℝ)-L)/scale ∧
    -(((fieldP y i:ℝ)-L)/scale) + bound (i+1) * (measuredP h)^2 / 8 ≤ P2 (i+1) (measuredP r) := by
  unfold Wave.leg at u
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at u
  simp only [Bool.and_eq_true] at u
  exact ⟨clamp_ok u.1.1,clamp_ok u.1.2,dual_ok (Nat.succ_pos i) hr u.2⟩

theorem poly_ok (hr : at40 m 0 ≤ 2*unit) (test : Wave.inner m s h = true) : PolyRow m s h := by
  unfold Wave.inner at test
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at test
  change (biasOK (biased104 m) && biasOK (biased104 s) &&
     every (Wave.leg (biased104 m) (biased104 s) h (at40 m 0)) 24) = true at test
  simp only [Bool.and_eq_true] at test
  have tick (i : ℕ) (u : i<24) := leg_ok hr (forall_ok test.2 i u)
  exact ⟨⟨test.1.1,fun i u => (tick i u).1⟩,⟨test.1.2,fun i u => (tick i u).2.1⟩,
         fun i u => (tick i u).2.2⟩

end
end T31.One.Lane.Fix
