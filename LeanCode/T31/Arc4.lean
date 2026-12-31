module
public import T31.FaceAngle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
open Real CaseGeometry Face
noncomputable section

def mon (k : ℕ) (x : ℝ) := x^k / (k:ℝ)
def poly : ℕ → ℝ → ℝ
  | 0,_ => 0
  | n+1,x => poly n x + mon (4*n+1) x - mon (4*n+3) x

theorem mon_deriv (k : ℕ) (x : ℝ) : HasDerivAt (mon (k+1)) (x^k) x := by
  have g := (hasDerivAt_pow (k+1) x).div_const ((k+1:ℕ):ℝ)
  rw [Nat.add_sub_cancel,mul_div_cancel_left₀ _ (by positivity)] at g
  exact g

theorem poly_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (poly n) ((1-x^(4*n))/(1+x^2)) x := by
  induction n with
  | zero =>
    simp [show poly 0 = fun _ => 0 by funext; rfl,hasDerivAt_const]
  | succ n ih =>
    rw [show poly (n+1) = fun t => poly n t + mon (4*n+1) t - mon (4*n+3) t by funext; rfl]
    rw [show (1-x^(4*(n+1)))/(1+x^2) = (1-x^(4*n))/(1+x^2) + x^(4*n) - x^(4*n+2) by
        rw [show 4*(n+1) = 4*n+4 by omega,pow_add,pow_add]
        field_simp
        ring]
    exact (ih.add (mon_deriv (4*n) x)).sub (mon_deriv (4*n+2) x)

theorem poly_zero (n : ℕ) : poly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [poly,ih,mon]

theorem poly_bounds {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    poly n x ≤ arctan x ∧ arctan x ≤ poly n x + mon (4*n+1) x := by
  have low := monotone_of_hasDerivAt_nonneg
    (fun t => (hasDerivAt_arctan t).sub (poly_deriv n t)) (by
      intro t
      change 0 ≤ 1/(1+t^2) - (1-t^(4*n))/(1+t^2)
      rw [← sub_div,sub_sub_cancel,pow_mul]
      positivity)
  have high := monotone_of_hasDerivAt_nonneg
    (fun t => ((poly_deriv n t).add (mon_deriv (4*n) t)).sub (hasDerivAt_arctan t)) (by
      intro t
      change 0 ≤ (1-t^(4*n))/(1+t^2) + t^(4*n) - 1/(1+t^2)
      rw [show (1-t^(4*n))/(1+t^2) + t^(4*n) - 1/(1+t^2) =
          t^(4*n) * t^2 / (1+t^2) by field_simp; ring,pow_mul]
      positivity)
  have a := low hx
  have b := high hx
  simp only [Pi.sub_apply,Pi.add_apply,poly_zero,arctan_zero,mon,pow_succ,mul_zero,
    zero_div,add_zero,sub_zero] at a b
  unfold mon
  rw [pow_succ]
  constructor <;> linarith only [a,b]

theorem poly_mono {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    poly n x ≤ poly (n+1) x := by
  rw [poly,le_sub_iff_add_le,add_le_add_iff_left]
  unfold mon
  exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx hx1 (by omega))
    (by positivity) (by exact_mod_cast (show 4*n+1 ≤ 4*n+3 by omega))

theorem poly_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) : 0 ≤ poly n x :=
  (monotone_nat_of_le_succ (poly_mono hx hx1)) (Nat.zero_le n)

theorem angle_arc {z x y : ℝ} (hd : 0 < Δ z x y) :
    angle z x y = π/2 - arctan ((z-x*y)/√(Δ z x y)) := by
  have a : 0 < √(Δ z x y) := sqrt_pos.mpr hd
  have lens : √(1 + ((z-x*y)/√(Δ z x y))^2) =
      √((1-x^2)*(1-y^2)) / √(Δ z x y) := by
    have e : (1-x^2)*(1-y^2) = Δ z x y + (z-x*y)^2 := by rw [Δ_eq]; ring
    rw [e,← Real.sqrt_div (by positivity),div_pow,Real.sq_sqrt hd.le,add_div,div_self hd.ne']
  unfold angle
  rw [arccos_eq_pi_div_two_sub_arcsin,arctan_eq_arcsin,lens,div_div_div_cancel_right₀ a.ne']

theorem half_arc {x y : ℝ} (hy : 0 < y) (hx : 0 ≤ x) (h : x ≤ y) :
    arctan (x/y) = π/4 - arctan ((y-x)/(x+y)) := by
  have e : (1:ℝ) * (-(x/y)) < 1 := by linarith [div_nonneg hx hy.le]
  have pos : 0 < 1+(x/y) := by positivity
  have pos2 : 0 < y+x := by positivity
  have z := arctan_add e
  rw [arctan_one,arctan_neg,show (1 + -(x/y))/(1-1 * -(x/y)) = (y-x)/(x+y) by rw [one_mul,sub_neg_eq_add,div_eq_div_iff pos.ne' (by positivity)]; field_simp; ring] at z
  linarith
end
end T31.One
