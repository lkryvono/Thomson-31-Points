module
public import T31.Dmax

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Z
open Zonal Two
noncomputable section

def arg (r : ℝ) := 1-r^2/2
def Z (n k : ℕ) (r : ℝ) := D n k (arg r)
def P1 (n : ℕ) (r : ℝ) := -r*Z n 1 r
def P2 (n : ℕ) (r : ℝ) := r^2*Z n 2 r-Z n 1 r
def P3 (n : ℕ) (r : ℝ) := 3*r*Z n 2 r-r^3*Z n 3 r
def P4 (n : ℕ) (r : ℝ) := r^4*Z n 4 r-6*r^2*Z n 3 r+3*Z n 2 r
def bound (n : ℕ) := 16*D n 4 1 + 24*D n 3 1 + 3*D n 2 1

theorem Z' (n k : ℕ) (r : ℝ) : HasDerivAt (Z n k) (-r*Z n (k+1) r) r := by
  have t : HasDerivAt arg (-r) r :=
    (((hasDerivAt_pow 2 r).div_const 2).const_sub 1).congr_deriv (by norm_num)
  exact ((D_deriv_all n k (arg r)).comp r t).congr_deriv (mul_comm ..)

theorem P1' (n : ℕ) (r : ℝ) : HasDerivAt (P1 n) (P2 n r) r := by
  refine HasDerivAt.congr_deriv ((hasDerivAt_id' r).neg.mul (Z' n 1 r)) ?_
  simp only [P2,Pi.neg_apply]
  ring

theorem P2' (n : ℕ) (r : ℝ) : HasDerivAt (P2 n) (P3 n r) r := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_pow 2 r).mul (Z' n 2 r)).sub (Z' n 1 r)) ?_
  simp only [P3,Nat.cast_ofNat]
  ring

theorem P3' (n : ℕ) (r : ℝ) : HasDerivAt (P3 n) (P4 n r) r := by
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' r).const_mul 3).mul (Z' n 2 r)).sub
    ((hasDerivAt_pow 3 r).mul (Z' n 3 r))) ?_
  simp only [P4,Nat.cast_ofNat]
  ring

theorem nbound (n : ℕ) : 0 ≤ bound n := by
  have z (k) : 0 ≤ D n k 1 := (abs_nonneg _).trans (Dmax n k (s:=1) (by norm_num))
  unfold bound
  linarith only [z 2,z 3,z 4]

theorem P4_bound (n : ℕ) (r : ℝ) (a : 0 ≤ r) (b : r ≤ 2) : |P4 n r| ≤ bound n := by
  have ax : |arg r| ≤ 1 := by rw [abs_le]; unfold arg; constructor <;> nlinarith
  have p := mul_le_mul (show r^4 ≤ (16:ℝ) by nlinarith [show r^2 ≤ 4 by nlinarith])
    (Dmax n 4 ax) (abs_nonneg _) (by norm_num)
  have q := mul_le_mul (show 6*r^2 ≤ (24:ℝ) by nlinarith) (Dmax n 3 ax) (abs_nonneg _) (by norm_num)
  unfold P4 bound Z
  refine le_trans (abs_add_le ..) (add_le_add (le_trans (abs_sub ..) (add_le_add ?_ ?_)) ?_)
  · rwa [abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^4)]
  · rwa [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 6*r^2)]
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  exact mul_le_mul_of_nonneg_left (Dmax n 2 ax) (by norm_num)

end
end T31.One.Z
