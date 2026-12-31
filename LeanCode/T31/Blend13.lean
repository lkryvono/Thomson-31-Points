module
public import T31.Step13
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed
noncomputable section

/-- R is the face residual in units 10^-10. D equals 10^7 times the angle
difference. u,v are the two slopes in thousandths. y,z are respectively
the clipped and requested slopes in billionths. a is in millionths. -/
theorem blend {R D a u v y z J K U P cost : ℝ} (hu : a*u ≤ y) (hv : y ≤ a*v)
    (lt : u < v) (j : J ≤ R + u*D) (k : K ≤ R + v*D)
    (q : 3000000*(v-u)*(U-P+cost) ≤ (a*v-y)*J + (y-a*u)*K)
    (e : (y-z)*D ≤ 3000000*cost) :
    U ≤ (a*R+z*D)/3000000 + P := by
  have t := q.trans (add_le_add (mul_le_mul_of_nonneg_left j (sub_nonneg.mpr hv))
    (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hu)))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  have h := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr lt.le)
  linarith only [t,h]

theorem extrapolate {D z y c : ℝ} (h : |D| ≤ 31500000) (k : 21*|z-y| ≤ 2*c) :
    (y-z)*D ≤ 3000000*c := by
  have a := (le_abs_self ((y-z)*D))
  rw [abs_mul,abs_sub_comm y z] at a
  have t := a.trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  linarith only [k,t]

theorem blend_encoded {J K U P l r den cost : ℕ} (h :
    den*U+((l+r)*G.H + den*cost) ≤ l*J + r*K + den*P) :
    (den:ℝ)*(money U-money P+cost) ≤ (l:ℝ)*money J + (r:ℝ)*money K := by
  have e : (den:ℝ)*U + (((l:ℝ)+r)*G.H+den*cost) ≤ (l:ℝ)*J+(r:ℝ)*K+den*P := by exact_mod_cast h
  unfold money
  linarith only [e]
end
end T31.Words
