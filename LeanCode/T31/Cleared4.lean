module
public import T31.Earned4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.One.Lane
open Cert
noncomputable section

def Finished (p : TP) (j a b c : ℕ) :=
  keyed p j (rect a b c) ∧ (skip p j = true ∨ Earned p j (rect a b c))

theorem done_hit {p : TP} {w : Wire} {a b c j : ℕ} (walk : walk4 p w = true)
    (A : Ordered a) (B : Ordered b) (C : Ordered c) (ok : EndTest (pad4 p w.n) w j a b c) :
    Finished p j a b c := by
  obtain ⟨i,u⟩ := ok
  cases t : w.exc.testBit (168*j)
  · rw [t,Bool.cond_false] at u
    obtain ⟨k,s|s⟩ := normal walk i t (Nat.eq_of_beq_eq_true u)
    · exact ⟨k,Or.inl s⟩
    exact ⟨k,Or.inr (plain_earned s)⟩
  rw [t,Bool.cond_true] at u
  exact scalar_earned walk i A B C u

theorem roots_of (p : TP) (m : ℕ) : ({p with cost:=m} : TP).roots = p.roots := rfl
theorem roots_pad (p : TP) (n : ℕ) : (pad4 p n).roots = p.roots := roots_of p (p.cost+rep 360 n * inc4)
theorem reached_hit {p : TP} {w : Wire} {x : ℕ → ℝ} {u v t : ℝ} (pass : walk4 p w = true)
    (ha : InRange x u (atN p.roots 24 0)) (hb : InRange x v (atN p.roots 24 1))
    (hc : InRange x t (atN p.roots 24 2)) :
    ∃ j a b c, j<w.n ∧ Finished p j a b c ∧ InRange x u a ∧ InRange x v b ∧ InRange x t c := by
  have r : route4 (pad4 p w.n) w = true := (Bool.and_eq_true_iff.mp (check_pad (walk_paid pass)).1).2
  rw [← roots_pad p w.n] at ha hb hc
  obtain ⟨j,a,b,c,k,l,m,n⟩ := reach_route r ha hb hc
  exact ⟨j,a,b,c,k.1,done_hit pass l.2.2 m.2.2 n.2.2 k,l,m,n⟩

theorem hit4_box {q : B4.Pack} {Y : Config} (ht : topology q.r.d = true) (box : Box Y q.r.d)
    {i : ℕ} (hi : i<58) {f : Cert.Face} {x : B4.Extra}
    (ok : B4.part q i f x = true) :
    ∃ j a b c, j<f.cp.nl ∧ Finished f.tp j a b c ∧ InRange (meshVal q.r.t) (xyz q Y i 0) a ∧
      InRange (meshVal q.r.t) (xyz q Y i 1) b ∧ InRange (meshVal q.r.t) (xyz q Y i 2) c := by
  simp only [B4.part,Bool.and_eq_true] at ok
  have hr (j : ℕ) (hj : j<3) := slice_range ht box hi hj (forall_ok ok.1.1.1.1.1.2 j hj)
  have size := Nat.eq_of_beq_eq_true ok.1.1.1.1.1.1.2
  rw [← size]
  exact reached_hit ok.2 (hr 0 (by decide)) (hr 1 (by decide)) (hr 2 (by decide))
end
end T31.One.Lane
