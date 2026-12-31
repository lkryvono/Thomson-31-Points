module
public import T31.DuesGate
@[expose] public section
noncomputable section
namespace G16.Zone
theorem joinRows {f : Nat → Nat → Nat → Bool} {i n : Nat}
    (h : Scope (fun j => Lanes.every (f i j) n) 0 n) :
    Scope (many n f) i (i+1) := by
  intro l b e
  rw [show l=i by omega]
  have v (k : Nat) (u : k≤n) : Lanes.every (fun j => Lanes.every (f i j) n) k=true := by
    induction k with
    | zero => rfl
    | succ k ih => exact Bool.and_eq_true_iff.mpr ⟨ih (by omega),h k (Nat.zero_le _) u⟩
  exact v n le_rfl
end G16.Zone
end
