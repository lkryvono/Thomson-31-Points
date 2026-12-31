module
public import T31.NodeLower9
public import T31.Payment9

/-!
`lowerSum9` adds the lower bounds for the 58 faces to a lower bound for the energy in a box.
-/

@[expose] public section
namespace T31.Node
open Cert T31.One T31.Assembly.Production
noncomputable section

/-- A prefix of the 58 prices, together with a bound on every corresponding face. -/
def Prefix9 (d : Data) (n : ℕ) (s : ℤ) : Prop :=
  ∃ t : ℕ → ℤ, ∑ i ∈ Finset.range n, t i = s ∧ ∀ i, i < n → FaceBound d i (t i)

theorem begin9 (d : Data) : Prefix9 d 0 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · simp
  · intro i hi
    omega

theorem push9 {d : Data} {n : ℕ} {a b : ℤ}
    (xs : Prefix9 d n a) (x : FaceBound d n b) : Prefix9 d (n+1) (a+b) := by
  obtain ⟨t, hsum, hf⟩ := xs
  refine ⟨fun k => if k = n then b else t k, ?_, ?_⟩
  · rw [Finset.sum_range_succ, if_pos rfl, ← hsum]
    apply congrArg (· + b)
    exact Finset.sum_congr rfl fun i hi => if_neg (ne_of_lt (Finset.mem_range.mp hi))
  · intro i hi
    change FaceBound d i (if i = n then b else t i)
    by_cases h : i = n
    · subst i
      simpa using x
    · rw [if_neg h]
      exact hf i (by omega)

theorem lowerSum9 {d : Data} (ht : topology d = true) (tot : total d = true)
    (m : Checked d) (rad : RadialOK d) (hk : knots d = true)
    {s : ℤ} (xs : Prefix9 d 58 s) (h : (d.debt : ℤ) < s) : Lower8 d := by
  obtain ⟨t,rfl,hf⟩ := xs
  exact lower9 ht tot m rad hk h hf

end
end T31.Node
