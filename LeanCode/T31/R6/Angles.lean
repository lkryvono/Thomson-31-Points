module
public import T31.R6.Frame

@[expose] public section
namespace T31.Neighbor
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

def J (x : ℝ) := 1.1508 - 0.57*x
def K : ℝ := 1.757
structure CapData (p b c x : ℝ) : Prop where
  pl : 0 ≤ p
  pu : p ≤ 0.1
  bl : 0.32+p ≤ |b|
  bu : |b|+p ≤ x
  xl : 0.4778 ≤ x
  xu : x ≤ 0.51044
  cl : J x-p ≤ |c|
  cu : |c| ≤ 1

theorem capData {p b c r : ℝ} (pl : 0 ≤ p) (bl : 0.32+p ≤ |b|) (bu : |b|+p ≤ 0.51044)
    (rr : 0 ≤ r ∧ r ≤ 0.39) (eq : b^2 + c^2 = 1 - 2*p - r*p^2) :
    CapData p b c (max 0.4778 (|b|+p)) := by
  let x := max (0.4778:ℝ) (|b|+p)
  have xl : 0.4778 ≤ x := le_max_left .. 
  have xu : x ≤ 0.51044 := max_le (by norm_num) bu
  have bx : |b|+p ≤ x := le_max_right ..
  have pu : p ≤ 0.1 := by linarith
  refine ⟨pl,pu,bl,bx,xl,xu,?_,?_⟩
  · have j : 0 ≤ 1-x^2-(J x)^2 := by
      unfold J
      nlinarith [mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr xu)]
    have t : 0 ≤ p*(2*x+2*J x-2-2.39*p) := by
      unfold J
      exact mul_nonneg pl (by linarith)
    have k := pow_le_pow_left₀ (abs_nonneg b) (le_sub_iff_add_le.mpr bx) 2
    rw [sq_abs] at k
    change J x - p ≤ _
    by_contra! h
    have e := pow_lt_pow_left₀ h (abs_nonneg c) (by decide : 2 ≠ 0)
    rw [sq_abs] at e
    linarith only [e,k,j,t,eq,mul_le_mul_of_nonneg_right rr.2 (sq_nonneg p)]
  · have h : c^2 ≤ 1 := by linarith [sq_nonneg b,mul_nonneg rr.1 (sq_nonneg p)]
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem outside {p b c r : ℝ} (pl : p < 0) (bu : b+p ≤ 0.51044)
    (rr : 0 ≤ r) (eq : b^2+c^2 = 1-2*p-r*p^2) : K*b+c+4*p ≤ K := by
  unfold K
  linarith only [pl,bu,eq,mul_nonneg rr (sq_nonneg p),sq_nonneg (b-0.51044),sq_nonneg (c-0.8599)]

variable {p b c x q e f y : ℝ}
theorem same (a : CapData p b c x) (t : CapData q e f y) (cs : 0 < c) (fs : 0 ≤ f)
    (sum : b*e < 0 → x+y ≤ 0.98854) :
    0.51044 < p+q+b*e+c*f := by
  have ac := a.cl
  have tf := t.cl
  rw [abs_of_pos cs] at ac
  rw [abs_of_nonneg fs] at tf
  have cx : 0.85 ≤ J x := by unfold J; linarith [a.xu]
  have cy : 0.85 ≤ J y := by unfold J; linarith [t.xu]
  have mul := mul_le_mul ac tf (by linarith [t.pu]) cs.le
  have low : J x * J y ≤ p+q+c*f := by
    have v : J x ≤ 1 := by unfold J; linarith [a.xl]
    have w : J y ≤ 1 := by unfold J; linarith [t.xl]
    linarith [mul_nonneg a.pl t.pl,mul_le_mul_of_nonneg_left v t.pl,mul_le_mul_of_nonneg_left w a.pl]
  rcases le_or_gt 0 (b*e) with h|h
  · nlinarith
  have u := sum h
  have g : - (b*e) ≤ x*y := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul (by linarith [a.bu,a.pl]) (by linarith [t.bu,t.pl]) (abs_nonneg _) (by linarith [a.xl])
  have z : x*y ≤ 0.98854^2/4 := by
    nlinarith [sq_nonneg (x-y),pow_le_pow_left₀ (by linarith [a.xl,t.xl]) u 2]
  unfold J at low
  linarith

theorem opposite (a : CapData p b c x) (t : CapData q e f y) (bs : b < 0)
    (cs : 0 < c) (fs : f < 0) (sum : b*e < 0 → x+y ≤ 0.98854) :
    K*e+f < K*b+c := by
  have ac := a.cl
  have tf := t.cl
  rw [abs_of_pos cs] at ac
  rw [abs_of_neg fs] at tf
  have s := a.bu
  rw [abs_of_neg bs] at s
  unfold K; unfold J at ac tf
  rcases le_or_gt e 0 with en|en
  · linarith [a.pl,t.pu,a.xu,t.xu]
  have u := sum (mul_neg_of_neg_of_pos bs en)
  have j := t.bu
  rw [abs_of_pos en] at j
  linarith [a.pl,t.pl]
end
end T31.Neighbor
