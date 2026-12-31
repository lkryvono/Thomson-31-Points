module
public import T31.Window

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T31.One
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem leg1 (x : ℝ) : Zonal.P 1 x = x := by
  unfold Zonal.P
  rw [Zonal.D_step (by decide : 0 < 1),Zonal.D_eq_top,Zonal.D_hi (by decide : 1 < 2)]
  norm_num [Zonal.top,Zonal.μ]
theorem leg2 (x : ℝ) : Zonal.P 2 x = (3*x^2-1)/2 := by
  unfold Zonal.P
  rw [Zonal.D_step (by decide : 0 < 2),Zonal.D_step (by decide : 1 < 2),
    Zonal.D_eq_top,Zonal.D_hi (by decide : 2 < 3)]
  norm_num [Zonal.top,Zonal.μ,Finset.prod_range_succ]
  ring

theorem two_zonal {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) (u : ℝ) :
    0 ≤ 1 + u * Zonal.P n ⟪x,y⟫ + (u * Zonal.P n ⟪x,y⟫ + u*u) := by
  let X : Fin 2 → V := ![x,y]
  have h := zonal_weights (X:=X) (![1,u] : Fin 2 → ℝ)
    (by intro i; fin_cases i <;> simp [X,hx,hy]) n
  simpa [Fin.sum_univ_two,X,real_inner_self_eq_norm_sq,hx,hy,Zonal.P_one,real_inner_comm y x] using h

theorem legabs {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) :
    |Zonal.P n ⟪x,y⟫| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith only [two_zonal hx hy n 1],by linarith only [two_zonal hx hy n (-1)]⟩

/-- The diagonal repair spends 31 scaled units per degree. -/
theorem gramBound {Y : Config} (hy : admissible Y) {M : Label → Label → ℝ}
    (sym : ∀ i j, M i j = M j i) (n : ℕ) (G : Label → Label → ℝ) (eps : ℝ)
    (h : ∀ i j, |M i j - ∑ k, G i k * G j k| ≤ eps/31) :
    -(∑ i, M i i) - 31*eps ≤ 2*pairs (fun i j => M i j * Zonal.P n ⟪Y i, Y j⟫) := by
  let P := fun i j => Zonal.P n ⟪Y i, Y j⟫
  have step (i j : Label) : (∑ k, G i k * G j k * P i j) - eps/31 ≤ M i j * P i j := by
    have r := mul_le_mul_of_nonneg_left (legabs (hy.2 i) (hy.2 j) n)
      (abs_nonneg (M i j - ∑ k, G i k * G j k))
    rw [← abs_mul,mul_one] at r
    have l := (abs_le.mp (r.trans (h i j))).1
    rw [← Finset.sum_mul]
    unfold P
    linarith only [l]
  have b := Finset.sum_le_sum (s:=univ) (fun i _ =>
    Finset.sum_le_sum (s:=univ) (fun j _ => step i j))
  have g : 0 ≤ ∑ i, ∑ j, ∑ k, G i k * G j k * P i j := by
    simp_rw [show ∀ i, ∑ j, ∑ k, G i k * G j k * P i j =
      ∑ k, ∑ j, G i k * G j k * P i j from fun _ => sum_comm]
    rw [sum_comm]
    exact sum_nonneg fun k _ => zonal_weights (fun i => G i k) hy.2 n
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  rw [sum_eq_diag_pairs (fun i j => M i j * P i j)
    (by intro i j; unfold P; rw [sym i j,real_inner_comm])] at b
  have diag : ∀ i, M i i * P i i = M i i := by
    intro i; simp [P,real_inner_self_eq_norm_sq,hy.2,Zonal.P_one]
  simp_rw [diag] at b
  push_cast at b
  change _ ≤ 2 * pairs (fun i j => M i j * P i j)
  linarith only [b,g]
end
end T31.One
