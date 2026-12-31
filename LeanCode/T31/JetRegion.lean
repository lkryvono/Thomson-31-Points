module
public import T31.JetWeighted

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {ep : EP} {a : ℕ → ℕ} {n i k r p b l h v z m : ℕ} {s : ℝ}

theorem Sensor.pin (u : Sensor d t a) (hk : knots d = true)
    (w : k<d.k-1) (lo : k*128 ≤ i) (hi : i≤k*128+128) :
    Slab (at40 d.kn k) (at40 d.kn (k+1)) (meshN t i) (meshN t i) (meshVal t i) ∧
    meshN t i ≤ geometry d (k+1) := by
  let j := i-k*128
  have b : j≤128 := by unfold j;omega
  have e : k*128+j = i := by unfold j;omega
  have T := u.atNode w b
  have s0 := T.slab (spanK hk w) b
  have p := T.adr
  rw [e] at s0 p
  refine ⟨s0,?_⟩
  unfold meshN
  rw [p]
  have z0 := (spanK hk w).width
  have c := Nat.mul_le_mul_left (geometry d (k+1)-at40 d.kn k) b
  unfold nodeR4
  omega

theorem StripTest.right_lt (u : StripTest d t ep m i l h v z) :
    (h-1)/128<d.k-1 := by have := u.last;have := u.length;omega

def InStrip (t : Tables) (d : Data) (l h k : ℕ) (s : ℝ) :=
  s ∈ Icc (meshVal t l) (meshVal t h) ∧ s ∈ Icc (knot d k) (endVal d k)

theorem to_meas {x y : ℕ} (a : x≤y) : measuredP x ≤ measuredP y :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr a) scale_pos.le

theorem middle_end (hk : knots d = true) (b : k+1<d.k-1) : endVal d k = knot d (k+1) := by
  have x : Nat.beq (k+1) (d.k-1) = false := Bool.eq_false_iff.mpr fun p =>
    b.ne (Nat.eq_of_beq_eq_true p)
  unfold endVal geometry
  rw [show Nat.sub d.k 1 = d.k-1 from rfl,x,Bool.cond_false];rfl

theorem StripTest.w_bounds (u : StripTest d t ep m i l h v z) (sn : Sensor d t a)
    (hk : knots d = true) (L : l/128≤k) (H : k≤(h-1)/128) (T : InStrip t d l h k s) :
    wReal d (m/2) k s ∈ Icc (2*measuredP (cutA v)) (2*measuredP (cutB v)) := by
  let p := Icc (2*measuredP (cutA v)) (2*measuredP (cutB v))
  let w := wReal d (m/2) k
  have b := u.right_lt
  have r := H.trans_lt b
  have span := spanK hk r
  have d0 := span.width.trans span.trim
  have lt0 : at40 d.kn k < at40 d.kn (k+1) := by omega
  have low : ∃ x, x≤s ∧ w x ∈ p := by
    rcases L.eq_or_lt with e|e
    · subst k
      exact ⟨_,T.1.1,pointW u.left (sn.pin hk r (by omega) (by omega)).1⟩
    refine ⟨_,T.2.1,?_⟩
    have H0 := realW ((u.above k L H).2 e)
    have endp : w (knot d k) = weight40 d d.w (m/2) k := by
      change val (rawW d d.w (m/2) k) + rise (at40 d.kn k) (at40 d.kn (k+1)) (rawW d d.w (m/2) k) (rawW d d.w (m/2) (k+1)) * (measuredP (at40 d.kn k) - measuredP (at40 d.kn k)) = _
      rw [sub_self,mul_zero,add_zero,val_W]
    rw [endp];exact H0
  have high : ∃ x, s≤x ∧ w x ∈ p := by
    rcases H.eq_or_lt with e|e
    · subst k
      exact ⟨_,T.1.2,pointW u.right (sn.pin hk r (by omega) (by have := u.length;omega)).1⟩
    refine ⟨knot d (k+1),T.2.2.trans_eq (middle_end hk (by omega)),?_⟩
    have H0 := realW ((u.above (k+1) (by omega) e).2 (by omega))
    have endp := ext_mix (rawW d d.w (m/2) k) (rawW d d.w (m/2) (k+1)) lt0 1
    simp only [mixR,sub_self,zero_mul,zero_add,one_mul,val_W] at endp
    change w (knot d (k+1)) = weight40 d d.w (m/2) (k+1) at endp
    rw [endp];exact H0
  obtain ⟨x,hx,wx⟩ := low
  obtain ⟨y,hy,wy⟩ := high
  obtain ⟨o,ho,F⟩ := mix_exists hx hy
  rw [← F,wReal,arc,ext_mid]
  exact mix_in' ho wx wy

end
end T31.One.Lane.Fix
