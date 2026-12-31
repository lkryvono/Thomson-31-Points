module
public import T31.JetFlip

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set
set_option maxRecDepth 8192
variable {d : Data} {k e i p q : ℕ} {t : Tables} {a r : ℕ → ℕ} {s : ℝ}

theorem Caps.turn (v : Caps d (2*e) k p s) (w : -(model d (2*e) k).z.dd s ≤ lc q 4)
    (u : OppLanes p q) : Caps d (2*e+1) k q s := by
  have t := flip_model d k e s
  constructor
  · rw [t.w,lc,← two_lanes u.a (by decide)];exact v.mr
  · rw [t.C,lc,← two_lanes u.a (by decide)];exact v.C
  · rw [t.Add,lc,← u.d];exact v.B
  · rw [t.Bdd,lc,← u.c];exact v.A
  · rwa [t.Zdd]
  · rw [show (2*e+1)/2=2*e/2 by omega,lc,← u.b];exact v.R
  · rw [t.Z,neg_neg,lc,← u.f];exact v.hi
  · rw [t.Z,lc,← u.e];exact v.lo
  · rw [t.D,neg_neg,lc,← u.h];exact v.dh
  · rw [t.D,lc,← u.g];exact v.dl
  · rw [t.A,lc,← u.j];exact v.bl
  rw [t.B,lc,← u.i];exact v.al

theorem Sensor.tab_both (u : Sensor d t a) (w : SpanK d k)
    (v : s ∈ Icc (knot d k) (endVal d k)) (ht : topology d = true)
    (he : e<87) (ok : B4.audit d t r e = true) :
    Caps d (2*e) k (atN (r (2*e)) 768 k) s ∧ Caps d (2*e+1) k (atN (r (2*e+1)) 768 k) s ∧
    good12 (atN (r (2*e)) 768 k) = true ∧ good12 (atN (r (2*e+1)) 768 k) = true := by
  have h := forall_ok (unbind (unbind (unbind (unbind ok)))) k (show k<d.k-1 by have := w.last;omega)
  have f := u.smooth_tab (dr:=2*e) w v ht (by omega) h
  refine ⟨f.1,f.1.turn f.2.1 f.2.2,?_⟩
  simp only [B4.smooth,Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem Sensor.tab {z : B4.Pack} (u : Sensor z.r.d z.r.t a) (w : SpanK z.r.d k)
    (v : s ∈ Icc (knot z.r.d k) (endVal z.r.d k)) (ht : topology z.r.d = true)
    (hi : i<174) (ok : B4.start z = true) :
    Caps z.r.d i k (atN (z.rows i) 768 k) s ∧ good12 (atN (z.rows i) 768 k) = true := by
  have p : i/2<87 := by omega
  have H := u.tab_both w v ht p (forall_ok (Bool.and_eq_true_iff.mp ok).2 _ p)
  rcases show i=2*(i/2) ∨ i=2*(i/2)+1 by omega with b|b
  · rw [b];exact ⟨H.1,H.2.2.1⟩
  rw [b]
  exact ⟨H.2.1,H.2.2.2⟩

end
end T31.One.Lane.Fix
