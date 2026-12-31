module
public import T31.Stationary

@[expose] public section

/-! P30. Transfer the characterization of minimizers to the public statement.
No estimates on the minimum or the trial point enter this step. -/
namespace T31
open Thomson31

theorem E_eq (Y : Configuration) : E Y = energy Y := by
  simp only [E, energy, Finset.sum_filter, one_div]

theorem admissible_iff (Y : Configuration) : admissible Y ↔ IsConfiguration Y :=
  and_comm

theorem unique_of_minimizers {Z : Configuration} (hz : IsConfiguration Z)
    (all : ∀ Y, minimizes Y → T31.Congruent Y Z) : IsUniqueMinimizer Z := by
  obtain ⟨W, hw⟩ := exists_minimizer Z ((admissible_iff Z).mpr hz)
  have he := energy_congruent (all W hw)
  have best : ∀ Y, admissible Y → energy Z ≤ energy Y :=
    fun Y hy => he.symm.trans_le (hw.2 Y hy)
  refine ⟨hz, fun Y hy => ?_⟩
  have ha := (admissible_iff Y).mpr hy
  rw [E_eq, E_eq]
  exact ⟨best Y ha, fun eq => all Y ⟨ha,fun U hu => eq.trans_le (best U hu)⟩,
    fun h => energy_congruent h⟩

/-- Two remaining inputs. The second can use stationarity by P2. -/
structure Hyp31 : Prop where
  root : ∃! d : Parameters, IsReference d
  classify : ∀ d, IsReference d → ∀ Y, minimizes Y → stationary Y → T31.Congruent Y (X d)

theorem thomson_31_points (h : Hyp31) : Statement := by
  obtain ⟨d,hd,hu⟩ := h.root
  exact ⟨d,hd,hu,unique_of_minimizers hd.2.1
    (fun Y hY => h.classify d hd Y hY (stationary_of_minimizes hY))⟩

end T31

-- The local theorem audit includes private lemmas.
