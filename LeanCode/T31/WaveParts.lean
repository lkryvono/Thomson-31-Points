module
public import T31.WaveRead
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert.Wave
noncomputable section
def seg (d : Data) (t : Tables) (hint : Nat → Nat) (k l n : Nat) :=
   every (fun j => bindN (Nat.add l j) fun u => bindN (Nat.add (Nat.mul k 128) u) fun i =>
     fixedR (t.mesh i) (hint i) && col d k u t.mesh t.span) n

theorem cat (f : Nat → Bool) (l n : Nat)
    (a : every f l = true) (b : every (fun j => f (Nat.add l j)) n = true) :
    every f (l+n) = true := by
   induction n with
   | zero => exact a
   | succ n ih =>
     rw [every,Bool.and_eq_true] at b
     exact Bool.and_eq_true_iff.mpr ⟨b.1,ih b.2⟩
theorem segAdd {d : Data} {t : Tables} {hint : Nat → Nat} {k l n : Nat}
    (a : seg d t hint k 0 l = true) (b : seg d t hint k l n = true) :
    seg d t hint k 0 (l+n) = true := by
   have e : ∀ i g, bindN (Nat.add 0 i) g = g i := by
     intro i g
     rw [show Nat.add 0 i = i from Nat.zero_add i]
     rfl
   simp only [seg,e] at a ⊢
   apply cat _ _ _ a
   simpa only [seg,show bindN = (fun x f => f x) by rfl] using b
theorem finish {d : Data} {t : Tables} {hint : Nat → Nat} {k : Nat}
    (a : seg d t hint k 0 129 = true)
    (b : endR d k t.span (hint (Nat.add (Nat.add (Nat.mul 128 (Nat.sub d.k 1)) 1) k)) = true) :
    strip d t hint k = true := by
   have e : ∀ i g, bindN (Nat.add 0 i) g = g i := by
     intro i g
     rw [show Nat.add 0 i = i from Nat.zero_add i]
     rfl
   simp only [seg,e] at a
   exact Bool.and_eq_true_iff.mpr ⟨b,a⟩
end
end Cert.Wave
