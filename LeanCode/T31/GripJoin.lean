module
public import T31.GripGate
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block CaseGeometry
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def segment (f : ℕ → Bool) (k n : ℕ) :=
  every (fun i => bindN (Nat.add k i) f) n
theorem pack_more {f : ℕ → Bool} {k n : ℕ} (a : every f k = true) (b : segment f k n = true) :
    every f (k+n) = true := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [segment,every,Bool.and_eq_true] at b
    rw [← Nat.add_assoc,every,Bool.and_eq_true]
    exact ⟨unbind b.1,ih b.2⟩
theorem all_ok {f : ℕ → Bool} {k : ℕ} (g : ∀ i, i<k → f i = true) :
    every f k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [every,Bool.and_eq_true]
    exact ⟨g k (by omega),ih (fun i h => g i (by omega))⟩
theorem pass_bill {q : B4.Pack} {n : ℕ} {f : Cert.Face} {x : B4.Extra}
    (a : guardCost q n f x = true)
    (b : jumpScore q n 0 f = true) (c : jumpScore q n 1 f = true) (d : jumpScore q n 2 f = true)
    (e : strips q f x = true) : paidAt q n f x = true :=
  Cert.join (Cert.join (Cert.join (Cert.join a b) c) d) e

end
end T31.One.Lane.Fix
