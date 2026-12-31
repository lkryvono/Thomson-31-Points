module
public import T31.Crossing
public import T31.Harmonic

@[expose] public section

/-! P9. The contribution at one edge. The functions of r may also be
interpolated choices provided the same values are used on both sides. -/
namespace T31.Face
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def C : ℝ := 0.852

structure Price where
  degree : ℕ
  h : ℕ → ℝ
  κ : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  G : ℝ → ℝ
  W : ℝ → ℝ
  lam : ℝ → ℝ
  M : ℝ → ℝ

namespace Price
variable (p : Price)

def H (t : ℝ) := series p.degree p.h t
def base : ℝ := (31^2 * p.h 0 - 31 * p.H 1) / 2
def rem (r : ℝ) := r⁻¹ - p.H (1 - r^2/2)
def slope (r : ℝ) := p.W r * p.b + (1 - p.W r) * p.d
def intercept (r : ℝ) := p.W r * p.a + (1 - p.W r) * p.c
def bound (r S : ℝ) := 4 - 8*p.lam r + (4-r^2)*(p.lam r)^2 + p.lam r*S

/-- S is the sum of the four leg squares. -/
def charge (r S turn : ℝ) :=
  if r ≤ C then p.κ * p.G r * (0.980 + r^2 - S)
  else p.intercept r - p.slope r * p.bound r S - p.M r * turn

/-- Half of the own-edge residual, plus the charge in this face alone. -/
def part (r u v : ℝ) :=
  p.rem r / 2 +
  if r ≤ C then p.κ * p.G r * ((0.980 + r^2)/2 - (u^2+v^2))
  else (p.intercept r - p.slope r * p.bound r 0)/2 -
    p.slope r * p.lam r * (u^2+v^2) + p.M r * (r^2-u^2-v^2)/(u*v)

def F (r u v : ℝ) := p.part r u v + p.part u v r + p.part v r u

structure Valid : Prop where
  harmonic : ∀ l, 1 ≤ l → l ≤ p.degree → 0 ≤ p.h l
  kap : 0 ≤ p.κ
  b0 : 0 ≤ p.b
  d0 : 0 ≤ p.d
  ab : 5*p.a ≤ 7*p.b
  cd : 5*p.c ≤ 7*p.d
  g : ∀ r, 0 ≤ r → r ≤ C → 0 ≤ p.G r ∧ p.G r ≤ 1
  long : ∀ r, C < r → r < 1.0623 →
    0 ≤ p.W r ∧ p.W r ≤ 1 ∧ 0 ≤ p.lam r ∧ 0 ≤ p.M r
  residual : ∀ r, C ≤ r → r ≤ 2 →
    0 ≤ p.rem r ∧ p.κ*(0.980-r^2) ≤ p.rem r ∧
    p.a-p.b*r^2 ≤ p.rem r ∧ p.c-p.d*r^2 ≤ p.rem r

theorem harmonic_base (hp : p.Valid) {Y : Config} (hy : admissible Y) :
    p.base ≤ T31.pairs (fun i j => p.H ⟪Y i, Y j⟫) := by
  have eq : p.H 1 = p.h 0 + ∑ l ∈ Icc 1 p.degree, p.h l := by
    have r : range (p.degree + 1) = insert 0 (Icc 1 p.degree) := by
      ext k; simp only [mem_range,mem_insert,mem_Icc];omega
    simp [H,series,r,sum_insert,Zonal.P_one]
  rw [base,eq]
  unfold H
  linarith [series_pairs hy.2 p.degree p.h hp.harmonic]

theorem part_symm (r u v : ℝ) : p.part r u v = p.part r v u := by
  unfold part
  split
  · ring
  · rw [mul_comm v u]
    ring

theorem parts {Y : Config} (i j k l : Label) :
    p.part (chord Y i j) (chord Y i k) (chord Y j k) +
    p.part (chord Y i j) (chord Y i l) (chord Y j l) =
    p.rem (chord Y i j) + p.charge (chord Y i j) (legs Y i j k l)
      (corner Y i j k + corner Y i j l) := by
  unfold part charge corner legs bound
  split <;> ring

theorem long_floor {r S : ℝ} (hr : C < r) (hu : r < 1.0623)
    (hs : 1.47 ≤ S - r^2) (hl : 0 ≤ p.lam r) : 1.4 ≤ p.bound r S := by
  unfold C at hr
  have ru : r^2 ≤ 1.26 := by nlinarith
  have rl : 0.70 ≤ r^2 := by nlinarith
  let z := p.lam r
  have eq : 4*(4-r^2)*(p.bound r S-1.4) =
      (2*(4-r^2)*z + (r^2+1.47-8))^2 +
      4*(4-r^2)*(1.47-1.4) - (r^2-1.47)^2 + 4*(4-r^2)*z*(S-r^2-1.47) := by
    unfold bound z;ring
  have sq : (r^2-1.47)^2 ≤ 0.77^2 := by nlinarith
  have m : 0 < 4*(4-r^2) := by linarith
  have last := mul_nonneg (mul_nonneg m.le hl) (sub_nonneg.mpr hs)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ m
  rw [eq]
  dsimp [z]
  linarith [sq_nonneg (2*(4-r^2)*p.lam r + (r^2+1.47-8))]

theorem charge_le (hp : p.Valid) {r s S turn : ℝ} (hr : 0 ≤ r) (hu : r < 1.0623)
    (hs : C ≤ s) (hv : s ≤ 2) (quad : r^2+s^2 ≤ S)
    (free : s^2 ≤ p.bound r S) (ht : 0 ≤ turn) :
    p.charge r S turn ≤ p.rem s ∧ (0 < p.charge r S turn → Eligible (r^2) S) := by
  obtain ⟨nz,g,a,c⟩ := hp.residual s hs hv
  unfold charge
  split
  next h =>
    obtain ⟨gl,gh⟩ := hp.g r hr h
    have hκ := hp.kap
    constructor
    · have h1 := mul_le_mul_of_nonneg_left (show 0.980+r^2-S ≤ 0.980-s^2 by linarith) (mul_nonneg hκ gl)
      have h2 := mul_le_mul_of_nonneg_left g gl
      have h3 := mul_le_mul_of_nonneg_right gh nz
      linarith
    · intro h0
      have := pos_of_mul_pos_right h0 (mul_nonneg hκ gl)
      exact .inl (by linarith)
  next h =>
    obtain ⟨wl,wh,hl,hm⟩ := hp.long r (lt_of_not_ge h) hu
    have w0 := sub_nonneg.mpr wh
    have hp0 : 0 ≤ p.slope r := add_nonneg (mul_nonneg wl hp.b0) (mul_nonneg w0 hp.d0)
    have turn0 := mul_nonneg hm ht
    constructor
    · have compare := mul_le_mul_of_nonneg_left free hp0
      have wa := mul_le_mul_of_nonneg_left a wl
      have wc := mul_le_mul_of_nonneg_left c w0
      unfold slope at compare
      unfold slope intercept
      linarith
    · intro h0
      refine .inr ⟨?_,?_⟩
      · unfold C at h; nlinarith
      by_contra! no
      have compare := mul_le_mul_of_nonneg_left (p.long_floor (lt_of_not_ge h) hu no hl) hp0
      have wa := mul_le_mul_of_nonneg_left hp.ab wl
      have wc := mul_le_mul_of_nonneg_left hp.cd w0
      unfold intercept slope at h0
      unfold slope at compare
      linarith

end Price
end
end T31.Face

-- The local theorem audit includes private lemmas.
