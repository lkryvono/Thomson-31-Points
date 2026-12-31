module
public import T31.HullEnergy

@[expose] public section
/-! Specialization to the functions of P9. Keep the interpolation length L
as a parameter so the result applies to the distinct coefficient data sets. -/
namespace T31.Face
noncomputable section

structure Coeff where
  degree : ℕ
  h : ℕ → ℝ
  κ : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  L : ℝ
  m₀ : ℝ
  m₁ : ℝ
  m₂ : ℝ

namespace Coeff
variable (c : Coeff)

def q (r : ℝ) := (r-C) / c.L
def price : Price where
  degree := c.degree
  h := c.h
  κ := c.κ
  a := c.a
  b := c.b
  c := c.c
  d := c.d
  G r := max 0 ((r-C+0.105)/0.105) ^ 2
  W r := (1-c.q r)^8
  lam r := 0.94 + 0.934*(r-C)
  M r := (c.m₀*(1-c.q r)^2 + 2*c.m₁*c.q r*(1-c.q r) + c.m₂*(c.q r)^2)/2

theorem valid
    (hl : 1.0623-C ≤ c.L)
    (harm : ∀ l, 1 ≤ l → l ≤ c.degree → 0 ≤ c.h l)
    (hk : 0 ≤ c.κ) (hb : 0 ≤ c.b) (hd : 0 ≤ c.d)
    (ha : 5*c.a ≤ 7*c.b) (hc : 5*c.c ≤ 7*c.d)
    (m0 : 0 ≤ c.m₀) (m1 : 0 ≤ c.m₁) (m2 : 0 ≤ c.m₂)
    (res : ∀ r, C ≤ r → r ≤ 2 →
      0 ≤ c.price.rem r ∧ c.κ*(0.980-r^2) ≤ c.price.rem r ∧
      c.a-c.b*r^2 ≤ c.price.rem r ∧ c.c-c.d*r^2 ≤ c.price.rem r) :
    c.price.Valid := by
  refine ⟨harm,hk,hb,hd,ha,hc,?_,?_,res⟩
  · intro r _ hr
    refine ⟨sq_nonneg _,pow_le_one₀ (le_max_left _ _) (max_le zero_le_one ?_)⟩
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.105)]
    linarith
  · intro r hr hr'
    have hL : 0 < c.L := by unfold C at hl;linarith
    have q0 : 0 ≤ c.q r := div_nonneg (sub_nonneg.mpr hr.le) hL.le
    have q1 : c.q r ≤ 1 := (div_le_iff₀ hL).mpr (by linarith)
    have t := sub_nonneg.mpr q1
    simp only [price]
    exact ⟨by positivity, pow_le_one₀ t (by linarith), by linarith, by positivity⟩

end Coeff
end
end T31.Face

-- The local theorem audit includes private lemmas.
