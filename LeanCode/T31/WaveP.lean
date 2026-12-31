module
public import T31.WaveSpan

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Z
variable {d : Data} {t : Tables} {k i j : ℕ} {a : ℕ → ℕ} {r : ℝ}

theorem Sensor.smoothP (u : Sensor d t a) (s : SpanK d k)
    (v : r ∈ Icc (knot d k) (endVal d k)) (hi : i<24) :
    -(P2 (i+1) r) ≤ channel104 (t.span k) i := by
  obtain ⟨j,hj,b⟩ := s.segment v
  obtain ⟨h,w⟩ := s.deltaR j
  have p : k<d.k-1 := by have := s.last;omega
  have l := u.gVal p hj.le
  have m := u.gVal p (show j+1≤128 by omega)
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h.le) w 2)
    (nbound (i+1))
  rw [neg_le]
  apply interp2 (i+1) h (by linarith [l.1]) (by linarith [m.2]) _ _ b
  · linarith only [f,u.P2node p hj.le hi]
  linarith only [f,u.P2node p (show j+1≤128 by omega) hi]

theorem Sensor.ending (u : Sensor d t a) (p : k<d.k-1) :
    let w := t.span k
    at40 w 0 = at40 d.kn k ∧ unit^4 ≤ at40 w 1 * (at40 d.kn k)^3 ∧
     invTable w (geometry d (k+1)) (a (128*(d.k-1)+1+k)) = true := by
  have b := (Bool.and_eq_true_iff.mp (u.strip p)).1
  unfold Wave.endR at b
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at b
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at b
  refine ⟨b.1.1,?_,b.2⟩
  rw [show unit^4=unit*unit*unit*unit by ring, show ∀ v w : ℕ, v*w^3=v*w*w*w by intros;ring]
  exact b.1.2

theorem Sensor.inside (u : Sensor d t a) (s : SpanK d k) (v : r ∈ Icc (knot d k) (endVal d k)) :
    r ∈ Icc (0.519:ℝ) 1.0623 := by
  have p : k<d.k-1 := by have := s.last;omega
  have l := (u.gVal p (show 0≤128 by omega)).1
  have h := (u.gVal p (show 128≤128 by omega)).2
  rw [Fix.gVal,s.last_eq] at h
  simp only [Fix.gVal,nodeR4,mul_zero,Nat.zero_div,add_zero] at l
  exact ⟨l.trans v.1,v.2.trans h⟩

end
end T31.One.Lane.Fix
