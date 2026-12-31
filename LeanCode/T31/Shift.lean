module
public import T31.Harm

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- Two rounding errors of at most 1/S each. -/
theorem roundPair {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {a b μ c ε h h' : ℝ}
    (j : h' = h + 2*(a * Zonal.P 1 ⟪x,y⟫ + b * Zonal.P 2 ⟪x,y⟫))
    (p : |a - μ*c| ≤ ε) (q : |b + μ/3| ≤ ε) :
    h' + μ*(⟪x,y⟫ - c)^2 ≤ h + μ*(1/3 + c^2) + 4*ε := by
  have mono {u : ℝ} (n : ℕ) (hu : |u| ≤ ε) : u * Zonal.P n ⟪x,y⟫ ≤ ε := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (legabs hx hy n)).trans hu
  have a1 := mono 1 p
  have a2 := mono 2 q
  rw [leg1] at a1 j
  rw [leg2] at a2 j
  linarith only [a1,a2,j]

abbrev Matrix31 := Label → Label → ℝ
structure Harmonic where
  M : Fin 24 → Matrix31
  G : Fin 24 → Matrix31
  err : Fin 24 → ℝ
  sym : ∀ l i j, M l i j = M l j i
  close : ∀ l i j, |M l i j - ∑ k, G l i k * G l j k| ≤ err l/31
def Harmonic.trace (m : Harmonic) :=
  ∑ l, ((∑ i, m.M l i i) + 31*m.err l)
def Harmonic.val (m : Harmonic) (Y : Config) (i j : Label) :=
  ∑ l, 2 * (m.M l i j * Zonal.P (l.val+1) ⟪Y i, Y j⟫)
theorem Harmonic.bound (m : Harmonic) {Y : Config} (hy : admissible Y) :
    -m.trace ≤ pairs (m.val Y) := by
  unfold Harmonic.val Harmonic.trace
  rw [pairs_sum univ (fun l i j => 2 * (m.M l i j * Zonal.P (l.val+1) ⟪Y i,Y j⟫)),← sum_neg_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [neg_add,← sub_eq_add_neg,pairs_mul]
  exact gramBound hy (m.sym l) (l.val+1) (m.G l) (m.err l) (m.close l)

def scale : ℝ := 10^11
def cap : ℝ := 385530838064 / 10^9
def center (d : Cert.Data) (i j : Label) :=
  (Ball.Cert.Packed.entry d.C i j : ℝ) / 10^11
def ball (d : Cert.Data) (Y : Config) :=
  (d.mu:ℝ)/scale * (Ball.Cert.Packed.dist d.C Y - d.T/scale)
def debit (d : Cert.Data) :=
  (d.mu:ℝ)/scale * (155 + pairs (fun i j => center d i j ^ 2) - d.T/scale) + 1860 / scale

/-- Covers any effective pair values whose two off-diagonal shifts obey roundPair. -/
theorem effective {Y : Config} (hy : admissible Y) (m : Harmonic) (d : Cert.Data)
    (ψ : Matrix31)
    (shift : ∀ i j, i < j →
      m.val Y i j + (d.mu:ℝ)/scale * (⟪Y i,Y j⟫ - center d i j)^2 + ψ i j ≤
      (chord Y i j)⁻¹ + (d.mu:ℝ)/scale * (1/3 + center d i j ^ 2) + 4/scale) :
    pairs ψ - m.trace - debit d ≤ energy Y - ball d Y := by
  have h := pairs_mono shift
  simp only [pairs_add,pairs_mul,pairs_const] at h
  have he : energy Y = pairs (fun i j => (chord Y i j)⁻¹) := rfl
  have he' : Ball.Cert.Packed.dist d.C Y = pairs
      (fun i j => (⟪Y i, Y j⟫ - center d i j)^2) := rfl
  unfold debit ball
  rw [he, he']
  rw [show 465*(4/scale) = 1860/scale by ring] at h
  linarith only [h,m.bound hy]
end
end T31.One
