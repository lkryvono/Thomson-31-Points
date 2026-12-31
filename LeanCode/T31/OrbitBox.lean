module
public import T31.OrbitEnclose
public import T31.OrbitDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-! Place the declared decimal box between the two certified balls.
The residual entries bound each partial derivative on the larger one. -/
namespace T31.Orbit
open CAP.Interval Finset Thomson31 T31.Root
noncomputable section
set_option maxHeartbeats 800000
def bigR : ℝ := 1/100000
def smallR : ℝ := 1/10^29

theorem near_mono {r s : ℝ} {d : Parameters} (h : Near r d) (hs : r ≤ s) : Near s d :=
  fun i => (h i).trans hs

theorem fit_large {d : Parameters} (h : Near bigR d) : Fits wide d := by
  apply near_mono h
  have hw : (wide : ℝ) = 1915619426082361072947933783937886479523423902730 := by
    exact_mod_cast (show wide = 1915619426082361072947933783937886479523423902730 by decide +kernel)
  rw [hw]
  norm_num [bigR,p]

theorem fit_small {d : Parameters} (h : Near smallR d) : Fits tiny d := by
  apply near_mono h
  have ht : (tiny : ℝ) = 1915619426082361072947934 := by
    exact_mod_cast (show tiny = 1915619426082361072947934 by decide +kernel)
  rw [ht]
  norm_num [smallR,p]

theorem radii : 0 < smallR ∧ smallR ≤ bigR := by norm_num [smallR,bigR]

theorem center_inside (a : A) :
    (lower a : ℝ)/100000 + smallR ≤ center a ∧
    center a ≤ ((lower a : ℝ)+1)/100000 - smallR := by
  fin_cases a <;> norm_num [lower,center,centerInt,p,smallR]

theorem box_of_small {d : Parameters} (h : Near smallR d) : InBox d := by
  intro i
  obtain ⟨hl,hu⟩ := center_inside i
  obtain ⟨h1,h2⟩ := abs_le.mp (h i)
  constructor <;> linarith

theorem near_of_box {d : Parameters} (h : InBox d) : Near bigR d := by
  intro i
  obtain ⟨hl,hu⟩ := center_inside i
  obtain ⟨h1,h2⟩ := h i
  have := radii.1
  unfold bigR
  rw [abs_le]
  constructor <;> linarith

theorem near_norm {r : ℝ} (hr : 0 ≤ r) (d : Parameters) :
    Near r d ↔ ‖d - center‖ ≤ r := by
  simp only [Near,pi_norm_le_iff_of_nonneg hr,Pi.sub_apply,Real.norm_eq_abs]

def product (M : A → A → ℝ) (v : Parameters) : Parameters :=
  fun i => ∑ j, M i j * v j
def T (d : Parameters) := d - product B (R.F d)
def DT (d : Parameters) (a b : A) : ℝ :=
  (if a=b then 1 else 0) - ∑ k, B a k * R.J d k b
def L (a b : A) := (mag (defect a b) : ℝ)/2^p

theorem initial (a : A) : |product B (R.F center) a| ≤ 1 / 10^40 := by
  have e := allF_spec checked_step a
  rw [Bool.and_eq_true] at e
  have hb : Has (start a) (product B (R.F center) a) :=
    sumF_has fun k => fmul_sound (int_has (inverseInt a k)) (force0_has k)
  apply (mag_bound hb e.1).trans
  have h := Nat.le_of_ble_eq_true e.2
  have hh : (10:ℝ)^40 * mag (start a) ≤ scale := by
    exact_mod_cast (show 10^40 * mag (start a) ≤ scale from h)
  rw [scale_eq] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact hh

theorem slope_bound (a : A) : ∑ b, L a b ≤ 1/2 := by
  have e := allF_spec checked_slope a
  rw [Bool.and_eq_true] at e
  have h : (2 : ℝ)*lip a ≤ scale := by
    exact_mod_cast (show 2*lip a ≤ scale from Nat.le_of_ble_eq_true e.2)
  rw [lip,sumN_cast,scale_eq] at h
  simp only [show ∀ i : Fin 10, Fin.ofNat 10 i.val = i from fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)] at h
  simp only [L,← sum_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact h

theorem DT_bound {d : Parameters} (hd : Near bigR d) (a b : A) : |DT d a b| ≤ L a b := by
  have e := allF_spec checked_slope a
  rw [Bool.and_eq_true] at e
  apply mag_bound _ (allF_spec e.1 b)
  have hc : Has (if a=b then one else zero) (if a=b then 1 else 0) := by
    split
    · exact one_has
    · exact zero_has
  exact fsub_sound hc (sumF_has fun k =>
    fmul_sound (int_has (inverseInt a k)) (jac_has (fit_large hd) k b))

theorem deriv_T (d : Parameters) (a b : A) {s : ℝ} (h : Near bigR (R.line d b s)) :
    HasDerivAt (fun t => T (R.line d b t) a) (DT (R.line d b s) a b) s := by
  have first : HasDerivAt (fun t => R.line d b t a) (if a=b then 1 else 0) s := by
    by_cases q : a=b
    · simp only [q,R.line,Function.update_self,if_true]
      exact hasDerivAt_id' s
    · simp only [R.line,Function.update_of_ne q,if_neg q]
      exact hasDerivAt_const _ _
  have g := R.deriv_F d b s (regular (fit_large h))
  have second : HasDerivAt (fun t => ∑ k, B a k * R.F (R.line d b t) k)
      (∑ k, B a k * R.J (R.line d b s) k b) s :=
    HasDerivAt.fun_sum fun k _ => (g k).const_mul _
  exact first.sub second

end
end T31.Orbit

-- The local theorem audit includes private lemmas.
