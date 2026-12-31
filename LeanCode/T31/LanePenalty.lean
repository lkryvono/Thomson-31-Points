module
public import T31.LaneSurface

@[expose] public section

/-! Interface from a checked geometry row to skip and the support
allowance. Zero-width axes cost zero. -/
namespace T31.One.Lane
open Cert CaseGeometry Set
noncomputable section

def PenSlice (l h u v j : ℝ) :=
  (l = h ∧ 0 ≤ j) ∨ Penalized l h u v j

def SupportFees (l h : Fin 3 → ℝ) (cost : ℝ) :=
  ∃ d e f : ℝ, d+e+f ≤ cost ∧
    (∀ y ∈ Icc (l 1) (h 1), ∀ z ∈ Icc (l 2) (h 2), PenSlice (l 0) (h 0) y z d) ∧
    (∀ z ∈ Icc (l 2) (h 2), ∀ x ∈ Icc (l 0) (h 0), PenSlice (l 1) (h 1) z x e) ∧
    (∀ x ∈ Icc (l 0) (h 0), ∀ y ∈ Icc (l 1) (h 1), PenSlice (l 2) (h 2) x y f)

def SupportRow (q : B4.Pack) (a b c v : ℕ) :=
  v.testBit 72 = false ∧ SupportFees (lows q a b c) (highs q a b c)
    (at56 (v >>> 80) 0)

theorem SupportRow.applied {q : B4.Pack} {a b c v j : ℕ} {p : TP}
    (h : SupportRow q a b c v) (bit : skip p j = v.testBit 72)
    (amt : skip p j = false → allow p j = at56 (v >>> 80) 0) :
    skip p j = false ∧ SupportFees (lows q a b c) (highs q a b c) (allow p j) := by
  have t := bit.trans h.1
  rw [amt t]
  exact ⟨t,h.2⟩
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
