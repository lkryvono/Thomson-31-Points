module
public import T31.Goals
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Rims T31.Axes
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

abbrev Target := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
structure Hue where
  size : ℕ
  weight : ℕ → ℕ
  cost : ℕ → ℕ → ℕ → ℤ
  debit : ℕ → ℕ → ℕ → ℕ → ℤ
  extra : ℕ → ℕ → ℕ → ℕ → ℤ
  poly : ℕ → ℕ → Bool → RP
  live : ℕ → ℕ → ℕ → ℕ → Bool

namespace Hue
variable (h : Hue)

def tax (i j k o : ℕ) := h.debit j k i o + h.debit k j i o + 2*h.extra j k i o

def transfer (i o : ℕ) (r : ℝ) :=
  (unitJet (h.poly i o (decide (852/1000 < r)))).v r

def axis (i j k o : ℕ) :=
  i<h.size ∧ j<h.size ∧ k<h.size ∧ o<h.size ∧
  (h.size=5 →
    (if i=4 then 1 else 0) + (if j=4 then 1 else 0) +
    (if k=4 then 1 else 0) + (if o=4 then 1 else 0) ≤ 1 ∧
    ((i=0 ∨ o=0) → j≠0 ∧ k≠0) ∧ (j=0 → k≠0))

def line (i j k l : ℕ) :=
  i<h.size ∧ j<h.size ∧ k<h.size ∧ l<25 ∧ h.live i j k l = true

def palette (bin : ℝ → ℕ) (target : Target) : Palette :=
  ⟨bin,h.weight,h.cost,h.tax,h.transfer,h.line,h.axis,target⟩

end Hue
end G16.Bridge
end
