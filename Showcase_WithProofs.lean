module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import T31.OrbitRoot
import T31.Final31

@[expose] public section

/-!
# The Thomson problem for 31 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 31`: the minimizer is unique up to orthogonal transformations
and relabelling of the points. It consists of one point on an axis of threefold symmetry, of six
triples of points in planes of symmetry through this axis, and of two sets of six points, and it is
determined by ten real numbers, which are the only numbers in a box of side length `10⁻⁵` for which
the thirty-one points are in equilibrium.

The definitions and the statement are those of `Showcase.lean`, word for word. The proof uses the
modules of the library in the folder `LeanCode`.
-/

noncomputable section

namespace Thomson31Points

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Thirty-one distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 31 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 465 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 31 → Point) : ℝ :=
  ∑ i : Fin 31, ∑ j : Fin 31 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 31)` is the type of the permutations of the
labels `0, …, 30`. -/
def Congruent (Y Z : Fin 31 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 31)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 31 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## Thirty-one points with a threefold axis -/

/-- For `(x, y, z) ≠ 0` the point of the unit sphere in the direction of `(x, y, z)`: the vector
divided by its length `√(x² + y² + z²)`. Here `!₂[x, y, z]` is the Euclidean vector with coordinates
`(x, y, z)`. -/
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

/-- The thirty-one points `X p` of the unit sphere for ten real numbers `p 0, …, p 9`: the points in
the directions of the following nine vectors and of all vectors that arise from them by permutations
of the coordinates.

* `(1, 1, 1)`: one point, the label `0`;
* `(1, p 0, 1)`, `(1, p 1, 1)`, `(p 4, 1, 1)`, `(-1, -1, p 5)`, `(p 8, -1, -1)` and `(-1, -1, p 9)`:
  three points each, the labels `1, 2, 3`; `4, 5, 6`; `13, 14, 15`; `16, 17, 18`; `25, 26, 27` and
  `28, 29, 30`;
* `(p 2, p 3, 1)` and `(p 6, p 7, -1)`: six points each, the labels `7, …, 12` and `19, …, 24`.

So every permutation of the coordinates maps the set of these points onto itself. The cyclic
permutations are the rotations by `±2π/3` about the axis through `(1, 1, 1)`, and the exchange of two
coordinates is a reflection in a plane through this axis. Here `![x₀, …, x₃₀]` is the family with the
entries `x₀, …, x₃₀`. -/
def X (p : Fin 10 → ℝ) : Fin 31 → Point :=
  ![direction 1 1 1,
    direction 1 (p 0) 1, direction (p 0) 1 1, direction 1 1 (p 0),
    direction 1 (p 1) 1, direction (p 1) 1 1, direction 1 1 (p 1),
    direction (p 2) (p 3) 1, direction (p 3) (p 2) 1, direction 1 (p 2) (p 3),
    direction 1 (p 3) (p 2), direction (p 3) 1 (p 2), direction (p 2) 1 (p 3),
    direction (p 4) 1 1, direction 1 (p 4) 1, direction 1 1 (p 4),
    direction (-1) (-1) (p 5), direction (p 5) (-1) (-1), direction (-1) (p 5) (-1),
    direction (-1) (p 7) (p 6), direction (p 7) (-1) (p 6), direction (p 6) (-1) (p 7),
    direction (p 6) (p 7) (-1), direction (p 7) (p 6) (-1), direction (-1) (p 6) (p 7),
    direction (p 8) (-1) (-1), direction (-1) (p 8) (-1), direction (-1) (-1) (p 8),
    direction (-1) (-1) (p 9), direction (p 9) (-1) (-1), direction (-1) (p 9) (-1)]

/-! ## The ten numbers -/

/-- The configuration `Y` is in equilibrium: at every point `Y i` the component of the Coulomb force
in the tangent plane of the sphere vanishes. The force of `Y j` on `Y i` is
`(Y i - Y j) / ‖Y i - Y j‖³`; for points of the unit sphere its component in the tangent plane at
`Y i` is `-(Y j - ⟨Y i, Y j⟩ Y i) / ‖Y i - Y j‖³`, where `⟨u, v⟩ = inner ℝ u v` is the inner
product. (The term with `j = i` is zero.) These are the equations for the critical points of the
energy on the product of thirty-one spheres. -/
def IsEquilibrium (Y : Fin 31 → Point) : Prop :=
  ∀ i, ∑ j, (1 / ‖Y i - Y j‖ ^ 3) • (Y j - inner ℝ (Y i) (Y j) • Y i) = 0

/-- The lower ends of the ten intervals in the next definition. -/
def p₀ : Fin 10 → ℝ :=
  ![4.72853, -0.18423, -0.49063, 0.10675, -1.50616, 1.41795, -0.13006, 0.36530, 0.19753, -2.44826]

/-- `p` is a reference point: every `p k` lies in the interval of length `10⁻⁵` that begins at
`p₀ k`, and the thirty-one points `X p` are in equilibrium. -/
def IsReferencePoint (p : Fin 10 → ℝ) : Prop :=
  (∀ k, p₀ k ≤ p k ∧ p k ≤ p₀ k + 1 / 10 ^ 5) ∧ IsEquilibrium (X p)

/-! ## The proof

The module `Final31` proves the proposition `Thomson31.Statement` of the module `Showcase31`, which
describes the same configuration in the notation of the proof. The lemmas below translate the
definitions of that module into those of this file. -/


/-- A direction is the vector divided by its norm. -/
private theorem direction_eq (x y z : ℝ) :
    direction x y z = ‖(!₂[x, y, z] : Point)‖⁻¹ • (!₂[x, y, z] : Point) := by
  rw [direction, one_div, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- The points `X p` are the points of the proof, with the same labels. -/
private theorem X_eq (p : Fin 10 → ℝ) : X p = Thomson31.X p := by
  funext i
  fin_cases i <;> exact direction_eq _ _ _

/-- The equations of equilibrium are those of the proof. -/
private theorem isEquilibrium_iff (Y : Fin 31 → Point) : IsEquilibrium Y ↔ Thomson31.Stationary Y := by
  simp only [IsEquilibrium, Thomson31.Stationary, one_div, inv_pow]

/-- The box is the box of the proof. -/
private theorem box_iff (p : Fin 10 → ℝ) :
    (∀ k, p₀ k ≤ p k ∧ p k ≤ p₀ k + 1 / 10 ^ 5) ↔ Thomson31.InBox p := by
  refine forall_congr' fun k => ?_
  have h : p₀ k = (Thomson31.lower k : ℝ) / 100000 := by
    fin_cases k <;> norm_num [p₀, Thomson31.lower]
  have h' : p₀ k + 1 / 10 ^ 5 = ((Thomson31.lower k : ℝ) + 1) / 100000 := by
    rw [h]; ring
  rw [h', h]

/-- A reference point is a reference point of the proof. There it is part of the definition that the
thirty-one points are distinct; `T31.Orbit.regular` proves this for all points of the box. -/
private theorem isReferencePoint_iff (p : Fin 10 → ℝ) :
    IsReferencePoint p ↔ Thomson31.IsReference p := by
  rw [IsReferencePoint, box_iff, isEquilibrium_iff, X_eq]
  exact ⟨fun h => ⟨h.1, T31.Orbit.regular (T31.Orbit.fit_large (T31.Orbit.near_of_box h.1)), h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

/-! ## The main theorem -/

/-- **The Thomson problem for 31 points.** There are ten real numbers `p = (p 0, …, p 9)` with the
following properties.

* `p` is the only reference point: it is the only point of the box
  `p₀ k ≤ p k ≤ p₀ k + 10⁻⁵`, `k = 0, …, 9`, for which the thirty-one points `X p` are in equilibrium.
  This determines the ten numbers.
* `X p` is a configuration of 31 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E (X p) ≤ E Y`, and equality holds exactly when `Y` arises from `X p` by an orthogonal
  transformation and a relabelling of the points. That the 31 points are distinct is part of the
  assertion, and it is proved, not assumed. -/
theorem thomson_31_points :
    ∃ p : Fin 10 → ℝ,
      (∀ q, IsReferencePoint q ↔ q = p) ∧
      IsUniqueMinimizer (X p) := by
  obtain ⟨p, hp, huniq, hconf, hmin⟩ := T31.Solve.final31
  refine ⟨p, fun q => ?_, ?_⟩
  · -- the reference point exists and is unique
    rw [isReferencePoint_iff]
    exact ⟨huniq q, by rintro rfl; exact hp⟩
  · -- the global minimum and its uniqueness
    rw [X_eq]
    exact ⟨hconf, hmin⟩

end Thomson31Points

end

/-- info: 'Thomson31Points.thomson_31_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson31Points.thomson_31_points
