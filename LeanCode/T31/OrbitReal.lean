module
public import T31.OrbitData
public import T31.Stationary
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Scalar formulas for the projected forces. These are the real quantities
enclosed by OrbitKernel. The parameters are absolute coordinates. -/
namespace T31.Orbit.R
open Thomson31 Finset
open scoped RealInnerProductSpace
noncomputable section

def pick (d : Parameters) (n : ℕ) : ℝ :=
  if h : n < 10 then d ⟨n,h⟩ else if n = 10 then 1 else -1

set_option maxHeartbeats 800000 in
theorem raw_apply (d : Parameters) (i : I) (k : K) :
    raw d i k = pick d (code i k) := by
  fin_cases i <;> fin_cases k <;> rfl

def ip (u v : K → ℝ) : ℝ := ∑ k, u k * v k
def dif (u v : K → ℝ) := fun k => u k - v k
def inv (u : K → ℝ) : ℝ := (Real.sqrt (ip u u))⁻¹
def du (b : A) (i : I) (k : K) : ℝ := if code i k = b.val then 1 else 0
def dx (d : Parameters) (b : A) (i : I) (k : K) : ℝ :=
  ‖raw d i‖⁻¹ * (du b i k - ip (X d i) (du b i) * X d i k)
def q (d : Parameters) (i j : I) := ‖X d i - X d j‖⁻¹
def dq (d : Parameters) (b : A) (i j : I) :=
  -(q d i j)^3 * ip (dif (X d i) (X d j)) (dif (dx d b i) (dx d b j))
def f (d : Parameters) (i j : I) (k : K) :=
  (q d i j)^3 * (X d j k - ip (X d i) (X d j) * X d i k)
def df (d : Parameters) (b : A) (i j : I) (k : K) :=
  let t := ip (X d i) (X d j)
  let dt := ip (dx d b i) (X d j) + ip (X d i) (dx d b j)
  let v := X d j k - t * X d i k
  let dv := dx d b j k - (dt * X d i k + t * dx d b i k)
  3 * (q d i j)^2 * dq d b i j * v + (q d i j)^3 * dv
def row (d : Parameters) (i : I) (k : K) :=
  ∑ j : I, if i = j then 0 else f d i j k
def F (d : Parameters) (a : A) := row d (sample a).1 (sample a).2
def J (d : Parameters) (a b : A) :=
  let i := (sample a).1
  ∑ j : I, if i = j then 0 else df d b i j (sample a).2

theorem inner_ip (u v : Point) : ⟪u,v⟫ = ip u v := by
  simp only [ip, PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem inv_norm (u : Point) : inv u = ‖u‖⁻¹ := by
  simp only [inv,← inner_ip,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem q_eq (d : Parameters) (i j : I) :
    q d i j = inv (dif (X d i) (X d j)) := (inv_norm (X d i - X d j)).symm

theorem row_eq (d : Parameters) (i : I) (k : K) :
    row d i k = rowForce (X d) i k := by
  change _ = (EuclideanSpace.projₗ k : Point →ₗ[ℝ] ℝ) (∑ j, forceTerm (X d i) (X d j))
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp [forceTerm]
  · rw [if_neg h]
    simp only [forceTerm,inner_ip]
    rfl

theorem stationary_iff (d : Parameters) :
    Stationary (X d) ↔ ∀ i k, row d i k = 0 := by
  constructor
  · intro h i k
    rw [row_eq, show rowForce (X d) i = 0 from h i]
    rfl
  · intro h i
    change rowForce (X d) i = 0
    ext k
    exact (row_eq d i k).symm.trans (h i k)

theorem row_tangent {d : Parameters} (hd : IsConfiguration (X d)) (i : I) :
    (∑ k : K, X d i k * row d i k) = 0 := by
  simp only [row_eq]
  exact (inner_ip (X d i) (rowForce (X d) i)).symm.trans (rowForce_tangent ⟨hd.2,hd.1⟩ i)

end
end T31.Orbit.R

-- The local theorem audit includes private lemmas.
