module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import T31.Showcase31

@[expose] public section

/-! Definitions of the statement of `Showcase.lean`: configurations of 31 unit vectors, the energy
and congruence. -/

open scoped BigOperators

namespace T31

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 31
abbrev Config := Fin 31 → V

noncomputable def energy (X : Fin 31 → V) : ℝ :=
  ∑ i : Fin 31, ∑ j : Fin 31, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 31 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 31)), ∀ i, Y i = R (X (σ i))

end T31

-- The local theorem audit includes private lemmas.
