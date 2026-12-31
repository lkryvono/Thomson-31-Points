module
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! # The Thomson problem for 31 points

The target proposition is `Thomson31.Statement`. The point set is a union of
orbits under permutations of the three Euclidean coordinates. The ten parameters
are specified by stationarity in a rational box.
-/
noncomputable section
namespace Thomson31
open scoped RealInnerProductSpace

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Configuration := Fin 31 → Point

def IsConfiguration (Y : Configuration) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- Each unordered pair occurs once. Only distinct points are admissible. -/
def E (Y : Configuration) : ℝ :=
  ∑ i : Fin 31, ∑ j : Fin 31 with i < j, 1 / ‖Y i - Y j‖

/-- Orthogonal maps include reflections. -/
def Congruent (Y Z : Configuration) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 31)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMinimizer (Z : Configuration) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-- Vanishing tangential force at each point. The diagonal summand is zero. -/
def Stationary (Y : Configuration) : Prop :=
  ∀ i, ∑ j, (‖Y i - Y j‖⁻¹)^3 • (Y j - ⟪Y i, Y j⟫ • Y i) = (0 : Point)

abbrev Parameters := Fin 10 → ℝ

/-- Directions before normalization. Substitute p = 1 and m = −1.
The axis is (1,1,1). The six triples are coordinate permutations of
(1,a,1), (1,b,1), (e,1,1), (−1,−1,f), (i,−1,−1), (−1,−1,j).
The two sextets are permutations of (c,d,1) and (g,h,−1). -/
def family {α : Type} (p m : α) (t : Fin 10 → α) : Fin 31 → Fin 3 → α :=
  let a := t 0
  let b := t 1
  let c := t 2
  let d := t 3
  let e := t 4
  let f := t 5
  let g := t 6
  let h := t 7
  let i := t 8
  let j := t 9
  ![![p, p, p],
    ![p, a, p], ![a, p, p], ![p, p, a],
    ![p, b, p], ![b, p, p], ![p, p, b],
    ![c, d, p], ![d, c, p], ![p, c, d],
    ![p, d, c], ![d, p, c], ![c, p, d],
    ![e, p, p], ![p, e, p], ![p, p, e],
    ![m, m, f], ![f, m, m], ![m, f, m],
    ![m, h, g], ![h, m, g], ![g, m, h],
    ![g, h, m], ![h, g, m], ![m, g, h],
    ![i, m, m], ![m, i, m], ![m, m, i],
    ![m, m, j], ![j, m, m], ![m, j, m]]

def raw (t : Parameters) (i : Fin 31) : Point :=
  WithLp.toLp 2 (family 1 (-1) t i)

def X (t : Parameters) (i : Fin 31) : Point :=
  ‖raw t i‖⁻¹ • raw t i

/-- Lower endpoints in units of 10⁻⁵, in order a through j. -/
def lower : Fin 10 → ℤ :=
  ![472853, -18423, -49063, 10675, -150616, 141795, -13006, 36530, 19753, -244826]

def InBox (t : Parameters) : Prop :=
  ∀ a, (lower a : ℝ) / 100000 ≤ t a ∧ t a ≤ ((lower a : ℝ) + 1) / 100000

def IsReference (t : Parameters) : Prop :=
  InBox t ∧ IsConfiguration (X t) ∧ Stationary (X t)

/-- The ten parameters are uniquely specified in the indicated box.
Precisely the orthogonal images and relabellings of X attain the minimum. -/
def Statement : Prop :=
  ∃ t : Parameters, IsReference t ∧ (∀ s, IsReference s → s = t) ∧
    IsUniqueMinimizer (X t)

end Thomson31
