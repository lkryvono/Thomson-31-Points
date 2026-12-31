module
public import T31.KnotTest

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
variable {s : ℝ} {w y k n : ℕ} {d : Data} {t : Tables}
theorem JE.get_q56 {x : Jet} {m a b c : ℕ} (h : JE (jet w m) x s a b c) :
    ((q56 w m):ℝ) ≤ x.v s ∧ x.v s ≤ ((q56 w (m+1)):ℝ) := by
  rw [cast_q56,cast_q56]
  unfold fld
  rw [← val_unb,← val_unb]
  have L := h.x.lo
  have R := h.x.hi
  dsimp only [jet,fromTab] at L R
  exact ⟨L,R⟩

theorem score_bound {Q : ParamsK ℚ} {A B : Fees Jet}
    (pass : scoreK Q w y = true)
    (lo : 0 ≤ q56 w 0) (lo' : 0 ≤ q56 w 6) (b : DenData w s)
    (h : difference A B s = resultK Q s) : Jumps A B s y := by
  obtain ⟨p,q⟩ := b.ri.get_q56
  obtain ⟨x,z⟩ := b.den.get_q56
  have P := maxp_ok Q.gain _ _ x z
  have M := maxp_ok (-Q.x) _ _ p q
  rw [Rat.cast_neg] at M
  have V := maxp_ok Q.x _ _ p q
  have lo : (0:ℝ)≤q56 w 0 := by exact_mod_cast lo
  have lo' : (0:ℝ)≤q56 w 6 := by exact_mod_cast lo'
  have lhs := mul_le_mul p x lo' (lo.trans p)
  have rhs := mul_le_mul q z (lo'.trans x) (lo.trans (p.trans q))
  rw [← Rat.cast_mul] at lhs rhs
  have W := maxp_ok Q.y _ _ lhs rhs
  simp only [scoreK,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨a0,a1⟩,a2⟩,a3⟩,a4⟩,a5⟩ := pass
  simp only [difference,resultK,ValuesK.mk.injEq] at h
  obtain ⟨e0,e1,e2,e3,e4⟩ := h
  constructor
  · rw [e0,← cast_q56];exact_mod_cast a0
  · rw [e1,← cast_q56];exact_mod_cast a1
  · rw [e1,← cast_q56];exact_mod_cast a2
  · rw [e2,← cast_q56,← mul_assoc,neg_one_mul]
    exact (add_le_add P M).trans (by exact_mod_cast a3)
  · rw [e3,← cast_q56]
    exact (add_le_add P V).trans (by exact_mod_cast a4)
  rw [e4,← cast_q56,mul_assoc]
  exact W.trans (by exact_mod_cast a5)

def pinK (w : ℕ) := Nat.ble U (at56 w 0) && Nat.ble U (at56 w 6)
theorem pinK_ok {i : ℕ} (a : U≤at56 w i) : 0 ≤ q56 w i :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr a)) (by norm_num)

theorem Sensor.knot {a : ℕ → ℕ} (u : Sensor d t a) (hk : knots d = true)
    (e : k+1<d.k-1) :
    DenData (t.mesh ((k+1)*128) >>> 80) (knot d (k+1)) := by
  have t0 := u.atNode e (show 0≤128 by decide)
  have h := t0.den
  have p := t0.adr
  simp only [add_zero,nodeR4,mul_zero,Nat.zero_div] at h p
  unfold meshVal at h
  rw [p] at h
  exact h

end
end T31.One.Lane.Fix
