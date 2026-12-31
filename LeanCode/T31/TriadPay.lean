module
public import T31.TriadRelay
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
namespace T31.One.Lane.Fix
open Cert Pool5 Cert.Triad5
noncomputable section
theorem cellsPaid {k kn : ℕ} {m : Fast4.Row} {w x y z v : ℕ} (H : k ≤ 23)
    (e : Triad5.check k kn m (site w x y z v) = true) :
    Pool5.line k kn m w x y z v = true := by
  have E (i : ℕ) : atN (atN v 18752 i) 64 0 = Fast4.column v i 0 :=
    (bitSlab5 v i 0 (by decide)).symm
  have J : every (fun i => bindN (atN w 24 i) fun p =>
    Nat.blt (atN p 12 0) (atN p 12 1) && Nat.ble (atN p 12 1) (Nat.mul (Nat.sub k 1) 128)) 3 =
    (axRange k (atN w 24 2) && axRange k (atN w 24 1) && axRange k (atN w 24 0)) := by
    simp only [every,bind_eq,axRange,Bool.and_true,Bool.and_assoc]
  simp only [Triad5.check,site,arm,E,Bool.or_eq_true,Bool.and_eq_true] at e
  simp only [Pool5.line,gridOK,J,Bool.or_eq_true,Bool.and_eq_true]
  rcases e with o|⟨r,h⟩
  · exact Or.inl o
  apply Or.inr
  cases t : w.testBit 72
  · simp only [t,Bool.cond_false,Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨s,a⟩,b⟩,c⟩,p⟩ := h
    refine ⟨⟨r,?_⟩,.inr ⟨⟨⟨a,b⟩,c⟩,slabCell (v:=v) H p⟩⟩
    exact ⟨s.1.1.1.1,⟨⟨⟨s.1.1.1.2,s.1.1.2⟩,s.1.2⟩,s.2⟩⟩
  · simp only [t,Bool.cond_true] at h ⊢
    exact ⟨⟨r,h⟩,.inl trivial⟩
theorem triadPaid {k kn n : ℕ} {p : Pool} {m front back : Fast4.Row} (H : k ≤ 23)
    (base : every (fun i => bindN (front i) (here k kn m p)) n = true)
    (eqs : every (share p n front back) p.n = true) :
    every (paying k kn m p) p.n = true := by
  apply all_ok
  intro i hi
  obtain ⟨j,u⟩ := Bool.and_eq_true_iff.mp (unbind (forall_ok eqs i hi))
  have K := forall_ok base _ (Nat.blt_eq.mp j)
  exact cellsPaid H (twinOk (unbind u) (k:=k) (kn:=kn) (m:=m) K)
theorem more5 (f : ℕ → Bool) (k n m : ℕ) (u : k+n=m)
    (a : every f k = true) (b : Fast4.segment f k n = true) : every f m = true := by
  rw [← u]
  exact @pack_more f k n a b
end
end T31.One.Lane.Fix
