module
public import T31.Ball.Data

@[expose] public section

/-! Midpoint subdivision for a univariate Bernstein form. -/
noncomputable section
namespace T31.Ball.Bern
set_option Elab.async false
set_option maxHeartbeats 600000
def mix (t a b : ℝ) := (1-t)*a+t*b
def curve : ℕ → ℝ → (ℕ → ℝ) → ℝ
| 0,_,f => f 0
| n+1,t,f => mix t (curve n t f) (curve n t (fun i => f (i+1)))

theorem congr_curve {n : ℕ} (t : ℝ) {f g : ℕ → ℝ}
    (h : ∀ i, i ≤ n → f i = g i) : curve n t f = curve n t g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [curve,curve]
    exact congrArg₂ (mix t) (ih (fun i hi => h i (by omega))) (ih (fun i hi => h (i+1) (by omega)))

theorem mix_curve (n : ℕ) (u v : ℝ) (f g : ℕ → ℝ) :
    mix u (curve n v f) (curve n v g) = curve n v (fun i => mix u (f i) (g i)) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [curve,curve,curve,← ih,← ih]
    unfold mix
    ring

theorem curve_step (n : ℕ) (u : ℝ) (f : ℕ → ℝ) :
    curve (n+1) u f = curve n u (fun i => mix u (f i) (f (i+1))) := by
  rw [curve,mix_curve]

theorem curve_left (n : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    curve n t (fun i => curve i (1/2) f) = curve n (t/2) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [curve_step,curve_step,← ih]
    refine congr_curve _ fun i _ => ?_
    rw [curve.eq_2,← mix_curve]
    unfold mix
    ring

theorem curve_right (n : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    curve n t (fun i => curve (n-i) (1/2) (fun j => f (i+j))) = curve n ((1+t)/2) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [curve_step,curve_step,← ih]
    refine congr_curve _ fun i hi => ?_
    rw [show n+1-i = n-i+1 by omega, Nat.add_sub_add_right,curve.eq_2,← mix_curve]
    simp only [show ∀ j, i+1+j = i+j+1 by intro; omega]
    unfold mix
    ring

theorem curve_swap (n m : ℕ) (u v : ℝ) (f : ℕ → ℕ → ℝ) :
    curve n u (fun i => curve m v (fun j => f i j)) =
      curve m v (fun j => curve n u (fun i => f i j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [curve,ih,ih (f:=fun i j => f (i+1) j),mix_curve]
    rfl

theorem curve_nn {n : ℕ} {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) {f : ℕ → ℝ}
    (hf : ∀ i, i ≤ n → 0 ≤ f i) : 0 ≤ curve n u f := by
  induction n generalizing f with
  | zero => exact hf 0 le_rfl
  | succ n ih =>
    rw [curve]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (ih (fun i hi => hf i (by omega))))
      (mul_nonneg hu.1 (ih (fun i hi => hf (i+1) (by omega))))
end T31.Ball.Bern
