module
public import T31.Certificates.Raw.Raw4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert
noncomputable section

def up (h x y u : ℝ) := (1-u)*x + u*y + h*u*(1-u)
def SupportsQuad (h x y z : ℝ) :=
  max x y ≤ z ∧ (max 0 (h-|x-y|))^2 ≤ 4*h*(z-max x y)

theorem quad_side {h x y z u : ℝ} (hh : 0 ≤ h) (le : y ≤ x) (t : 0 ≤ u)
    (a : x ≤ z) (b : (max 0 (h-(x-y)))^2 ≤ 4*h*(z-x)) : up h x y u ≤ z := by
  rcases le_or_gt h (x-y) with small|large
  · have l := mul_le_mul_of_nonneg_right small t
    unfold up
    linarith only [l,a,mul_nonneg hh (sq_nonneg u)]
  rw [max_eq_right (sub_nonneg.mpr large.le)] at b
  have pos := lt_of_le_of_lt (sub_nonneg.mpr le) large
  apply le_of_mul_le_mul_left _ (show 0 < 4*h by positivity)
  unfold up
  linarith only [b,sq_nonneg (2*h*u-(h-(x-y)))]

theorem quad_bound {h x y z u : ℝ} (hh : 0 ≤ h) (t : 0 ≤ u) (s : u ≤ 1)
    (g : SupportsQuad h x y z) : up h x y u ≤ z := by
  unfold SupportsQuad at g
  rcases le_total y x with h1|h1
  · rw [max_eq_left h1,abs_of_nonneg (sub_nonneg.mpr h1)] at g
    exact quad_side hh h1 t g.1 g.2
  rw [max_eq_right h1,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h1)] at g
  rw [show up h x y u = up h y x (1-u) by unfold up;ring]
  exact quad_side hh h1 (sub_nonneg.mpr s) g.1 g.2

theorem up_mono {h x y x' y' u : ℝ} (a : x ≤ x') (b : y ≤ y') (t : 0 ≤ u) (s : u ≤ 1) :
    up h x y u ≤ up h x' y' u := by
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr s))
    (mul_le_mul_of_nonneg_left b t)) _

theorem scalar_curve (h x y : ℕ) :
    SupportsQuad h x y (curve h x y) := by
  let m := h-(x-y)-(y-x)
  let u := (m*m+4*h-1)/(4*h)
  have e : curve h x y = (x-y)+y+u := rfl
  have l : ((x-y+y:ℕ):ℝ) = max (x:ℝ) (y:ℝ) := by
    rcases le_total x y with q|q
    · rw [Nat.sub_eq_zero_of_le q,zero_add,max_eq_right (by exact_mod_cast q)]
    rw [Nat.sub_add_cancel q,max_eq_left (by exact_mod_cast q)]
  have g : (m:ℝ) = max 0 ((h:ℝ)-|(x:ℝ)-y|) := by
    have d : (((x-y)+(y-x):ℕ):ℝ) = |(x:ℝ)-y| := by
      rcases le_total y x with q|q
      · rw [Nat.sub_eq_zero_of_le q,add_zero,Nat.cast_sub q,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr q))]
      rw [Nat.sub_eq_zero_of_le q,zero_add,Nat.cast_sub q,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast q))]
    unfold m
    rw [Nat.sub_sub,← d]
    rcases le_total h ((x-y)+(y-x)) with q|q
    · rw [Nat.sub_eq_zero_of_le q,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast q))]
    rw [Nat.cast_sub q,max_eq_right (sub_nonneg.mpr (by exact_mod_cast q))]
  unfold SupportsQuad
  rw [e,Nat.cast_add,l,← g,add_sub_cancel_left]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  by_cases z : h=0
  · have b : m=0 := by unfold m;omega
    simp [b,z]
  have p : 0 < 4*h := by omega
  have c := ceil_div (m*m) p
  rw [show m*m+(4*h-1)=m*m+4*h-1 by omega,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at c
  rw [mul_comm (4*(h:ℝ)),sq]
  exact (div_le_iff₀ (by positivity : 0 < 4*(h:ℝ))).mp c
end
end T31.One
