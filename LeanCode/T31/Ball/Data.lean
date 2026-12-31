module
public import T31.Showcase31
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! P24. The fields of a comparison and its soundness obligation.
The scalar polynomial includes the correction for tolerance in slots 0 and 7. -/
noncomputable section
namespace T31.Ball
open Finset
open scoped RealInnerProductSpace
set_option Elab.async false
abbrev V := Thomson31.Point
abbrev Config (n : ℕ) := Fin n → V
variable {n : ℕ}
def admissible (X : Config n) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1
def stationary (Y : Config n) : Prop :=
  ∀ i, ∑ j, (‖Y i - Y j‖⁻¹)^3 • (Y j - ⟪Y i, Y j⟫ • Y i) = (0 : V)
def chord (Y : Config n) (i j : Fin n) : ℝ := ‖Y i - Y j‖
def pairSum (f : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, if i < j then f i j else 0
def energy (Y : Config n) : ℝ := pairSum fun i j => ‖Y i - Y j‖⁻¹
def gram (X Y : Config n) : ℝ := ∑ i, ∑ j, if i < j then (⟪Y i, Y j⟫ - ⟪X i, X j⟫)^2 else 0
def mass (d : Config n) : ℝ := ∑ i, ‖d i‖ ^ 2
def FrameLower (X : Config n) (α : ℝ) := ∀ v : V, α * ‖v‖^2 ≤ ∑ i, ⟪X i,v⟫^2
def Gauge (X d : Config n) : Prop := ∀ k l : Fin 3, ∑ i, d i k * X i l = ∑ i, d i l * X i k
def pol (b : Fin 11 → ℝ) (p q L : ℝ) : ℝ :=
  q * (b 0 + b 2 * p + b 4 * q + b 5 * p ^ 2) + p ^ 2 * (b 1 + b 3 * p + b 6 * p ^ 2) +
    L * (b 7 + b 8 * p + b 9 * q + b 10 * p ^ 2)

/-- The term of a pair in the force identity, for the distances `s` in the reference and `r` in the configuration. -/
def truth (γ s r p q L : ℝ) : ℝ :=
  (1 + 2 * γ) * (r⁻¹ - s⁻¹) + (1 + γ) * (s⁻¹ ^ 3 * (s ^ 2 / 4 * (L + q / 2) + p)) -
    γ * (r⁻¹ ^ 3 * (r ^ 2 / 4 * (L + q / 2) - (p + q)))

/-- The scalar inequality of a pair. -/
def SlotOK (γ R2 : ℝ) (b : Fin 11 → ℝ) (s lo hi : ℝ) : Prop :=
  ∀ r q L : ℝ, 0 < r → lo ≤ r → r ≤ hi → (r - s) ^ 2 ≤ q → 0 ≤ L → L + q / 2 ≤ R2 →
    (r^2 - s^2)^2 ≤ 4 * (8 - s^2 - r^2) * L →
    pol b ((r ^ 2 - s ^ 2 - q) / 2) q L ≤ truth γ s r ((r ^ 2 - s ^ 2 - q) / 2) q L
def polSum (X : Config n) (w : Fin n → Fin n → Fin 11 → ℝ) (d : Config n) : ℝ :=
  pairSum fun i j => pol (w i j) ⟪X i - X j, d i - d j⟫ (‖d i - d j‖ ^ 2) (‖d i‖ ^ 2 + ‖d j‖ ^ 2 - ‖d i - d j‖ ^ 2 / 2)

structure Data (n : ℕ) where
  α : ℝ
  R2 : ℝ
  T : ℝ
  γ : ℝ
  lo : Fin n → Fin n → ℝ
  hi : Fin n → Fin n → ℝ
  w : Fin n → Fin n → Fin 11 → ℝ

inductive Factor (n : ℕ)
| plain | radial | edge (i j : Fin n) (lt : i < j)

def Factor.atD (b : Data n) (X d : Config n) : Factor n → ℝ
| .plain => 1
| .radial => b.R2 - mass d
| .edge i j _ => b.hi i j ^ 2 - ‖X i - X j + (d i - d j)‖ ^ 2

def form {k : ℕ} (K : Fin k → Fin k → ℝ) (f : Fin k → ℝ) :=
  ∑ i, ∑ j, f i * K i j * f j

structure Block (n : ℕ) where
  k : ℕ
  K : Fin k → Fin k → ℝ
  f : Config n → Fin k → ℝ
  scale : Factor n
  psd : ∀ v, 0 ≤ form K v

abbrev Coord (n : ℕ) := Fin n × Fin 3
structure Residue (n : ℕ) where
  coeff : ℝ
  i : Coord n
  j : Coord n
  extra : List (Coord n)
def Residue.eval (d : Config n) (r : Residue n) : ℝ :=
  r.coeff * (d r.i.1 r.i.2 * d r.j.1 r.j.2 *
    (r.extra.map fun p => d p.1 p.2).prod)

structure Certificate (X : Config n) (b : Data n) where
  frame : FrameLower X b.α
  radius : 0 ≤ b.R2 ∧ b.R2 ≤ 1 ∧ b.R2 < b.α
  small : 12*b.T < b.α^2
  limit : b.T ≤ b.α*b.R2 - 5*b.R2^2/12
  slope : -(1/2) < b.γ
  slots : ∀ i j, i < j → SlotOK b.γ b.R2 (b.w i j) (chord X i j) (b.lo i j) (b.hi i j)
  k : ℕ
  K : Fin k → Fin k → ℝ
  f : Config n → Fin k → ℝ
  lift : ∀ d, mass d ≤ ∑ i, (f d i)^2
  m : ℝ
  psd : ∀ v, m * ∑ i, (v i)^2 ≤ form K v
  blocks : List (Block n)
  residual : List (Residue n)
  margin : (residual.map fun r => |r.coeff|).sum < m
  identity : ∀ d, (∀ i, ‖X i + d i‖ = 1) → Gauge X d →
    polSum X b.w d = form K (f d) +
      (blocks.map fun a => Factor.atD b X d a.scale * form a.K (a.f d)).sum +
      (residual.map (Residue.eval d)).sum

def InWindows (b : Data n) (Y : Config n) : Prop :=
  ∀ i j, i < j → b.lo i j ≤ chord Y i j ∧ chord Y i j ≤ b.hi i j

def Exterior : Prop := ∀ {n : ℕ} {X Y : Config n} {b : Data n},
  admissible X → stationary X → admissible Y → stationary Y → energy Y ≤ energy X →
  Certificate X b → InWindows b Y → (¬ ∃ Q : V ≃ₗᵢ[ℝ] V, Q ∘ Y = X) → b.T < gram X Y
end T31.Ball
