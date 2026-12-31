module
public import T31.TwoLegendre
public import T31.FaceAngle

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Z
open Zonal Two
noncomputable section

def H (n k : ℕ) (s : ℝ) :=
  μ n k * D n k s ^ 2 + (1-s^2)*D n (k+1) s ^ 2

theorem H' {n k : ℕ} (a : k < n) (s : ℝ) :
    HasDerivAt (H n k) ((4*(k:ℝ)+2)*s*D n (k+1) s ^ 2) s := by
  refine HasDerivAt.congr_deriv ((((D_deriv_all n k s).pow 2).const_mul (μ n k)).add
    (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_pow 2 s)).mul ((D_deriv_all n (k+1) s).pow 2))) ?_
  simp only [Pi.sub_apply,Nat.cast_ofNat]
  linear_combination 2 * D n (k+1) s * D_rec a.le s

theorem negSq {n k : ℕ} (h : k ≤ n) : D n k (-1)^2 = D n k 1 ^ 2 := by
  induction h using Nat.decreasingInduction with
  | self => rw [D_eq_top,D_eq_top]
  | of_succ j hj ih =>
    rw [D_step hj,D_step hj]
    norm_num [div_pow,mul_pow,ih]

theorem Hmax {n k : ℕ} (a : k < n) {s : ℝ} (h : |s| ≤ 1) : H n k s ≤ H n k 1 := by
  rcases le_total s 0 with l|l
  · have m : AntitoneOn (H n k) (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _) (fun x _ => (H' a x).continuousAt.continuousWithinAt)
        (fun x _ => (H' a x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(H' a x).deriv]
      have g : x ≤ 0 := Set.mem_Iic.mp (interior_subset hx)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) g) (sq_nonneg _)
    have t := m (Set.mem_Iic.mpr (by norm_num : (-1:ℝ) ≤ 0)) l (abs_le.mp h).1
    refine le_trans t ?_
    norm_num [H,negSq a.le]
  have m : MonotoneOn (H n k) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ => (H' a x).continuousAt.continuousWithinAt)
      (fun x _ => (H' a x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(H' a x).deriv]
    have g : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
    positivity
  exact m l (Set.mem_Ici.mpr zero_le_one) (abs_le.mp h).2

theorem Dmax (n k : ℕ) {s : ℝ} (h : |s| ≤ 1) : |D n k s| ≤ D n k 1 := by
  rcases lt_or_ge n k with z|z
  · simp [D_hi z]
  have nz : 0 ≤ D n k 1 := by
    rw [D_one z]
    exact Finset.prod_nonneg fun j hj => div_nonneg (μ_pos ((Finset.mem_range.mp hj).trans_le z)).le (by positivity)
  rcases z.eq_or_lt with rfl|a
  · rw [D_eq_top,D_eq_top]; rw [D_eq_top] at nz; exact le_of_eq (abs_of_nonneg nz)
  have w : 0 ≤ (1-s^2)*D n (k+1) s^2 :=
    mul_nonneg (sub_nonneg.mpr (by nlinarith [abs_le.mp h])) (sq_nonneg _)
  have t := Hmax a h
  norm_num [H] at t
  have v := le_of_mul_le_mul_left ((le_add_of_nonneg_right w).trans t) (μ_pos a)
  nlinarith [sq_abs (D n k s)]
end
end T31.One.Z
