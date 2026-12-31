module
public import T31.Toll13
@[expose] public section
noncomputable section
namespace G16.Toll
structure Account where
  rate : Mat
  debit : Nat → Debit
  size : Nat
def Account.Paid (x : Account) := x.rate.narrow = true ∧ Good x.rate x.debit 0 x.size
abbrev Ledger := Nat → Account
def Balanced (a : Ledger) (l u : Nat) := ∀ j, l≤j → j<u → (a j).Paid
def attach (m : Nat) (a b : Ledger) : Ledger :=
  fun i => bif Nat.blt i m then a i else b i
theorem page {v : Account} (i k : Nat) (h : v.Paid) :
    Balanced (fun _ => v) i k := fun _ _ _ => h
theorem bind {x y : Ledger} {l u : Nat} (m : Nat) (a : Balanced x l m) (b : Balanced y m u) :
    Balanced (attach m x y) l u := by
  intro i s t
  unfold attach
  cases h : Nat.blt i m
  · have g : m ≤ i := by
      by_cases z : i<m
      · have := Nat.blt_eq.mpr z
        simp [h] at this
      · omega
    exact b _ g t
  · exact a _ s (Nat.blt_eq.mp h)
end G16.Toll
end
