module
public import T31.R6.Jets

@[expose] public section
namespace T31.Face.Coeff
noncomputable section
/-- Node and closed-interval fields in actual units, endpoint values supplied by the caller. -/
structure Hit (c : Coeff) (z : ℕ) (r A B m M : ℝ) : Prop where
  φ : A ≤ (c.φ z).v r
  β : B ≤ (c.β z).v r
  μ : m ≤ (c.μ z).v r ∧ (c.μ z).v r ≤ M

structure Rail (c : Coeff) (z : ℕ) (r A b B m M q Q b0 l u : ℝ) : Prop where
  φ : (c.φ z).dd r ≤ A
  β : b ≤ (c.β z).dd r ∧ (c.β z).dd r ≤ B
  μ : m ≤ (c.μ z).dd r ∧ (c.μ z).dd r ≤ M
  μ2 : q ≤ ((c.μ z).mul Jet.square).dd r ∧ ((c.μ z).mul Jet.square).dd r ≤ Q
  β0 : (c.β z).v r ≤ b0
  μ0 : l ≤ (c.μ z).v r ∧ (c.μ z).v r ≤ u
end
end T31.Face.Coeff
