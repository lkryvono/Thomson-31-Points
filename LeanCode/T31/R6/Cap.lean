module
public import T31.R6.Angles

@[expose] public section
namespace T31.Neighbor
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

structure Position {Y : Config} (A : Faceted Y) (i j : Label) (f : Chart) : Prop where
  hy : minimizes Y
  sep : Separated Y
  close : ∀ a z, a ≠ z → chord Y a z ≤ 0.853 → A.Edge a z
  none : ¬∃ k, A.Edge i k ∧ A.Edge j k
  pi0 : f.p (Y i) = 0
  pj0 : f.p (Y j) = 0
  bi : f.b (Y i) = -1
  bj : f.b (Y j) = 1
  ci : f.c (Y i) = 0
  cj : f.c (Y j) = 0

def Chart.width (f : Chart) (x : V) := max 0.4778 (|f.b x|+f.p x)
variable {Y : Config} {A : Faceted Y} {i j k l : Label} {f : Chart}
namespace Position
variable (h : Position A i j f)
include h
theorem di (w : Label) :
    chord Y i w ^ 2 = 2*f.d*(1-f.p (Y w)+f.b (Y w)) := by
  rw [chord_sq h.hy.1.2,f.dot,h.pi0,h.bi,h.ci]
  ring
theorem dj (w : Label) :
    chord Y j w ^ 2 = 2*f.d*(1-f.p (Y w)-f.b (Y w)) := by
  rw [chord_sq h.hy.1.2,f.dot,h.pj0,h.bj,h.cj]
  ring
theorem sep_dot (a z : Label) (az : a ≠ z) :
    ⟪Y a,Y z⟫ < 1-f.d+f.d*0.51044 := by
  have v := h.sep _ _ az
  nlinarith [f.hi,chord_sq h.hy.1.2 a z]
theorem bound (iz : i ≠ k) (jz : j ≠ k) : |f.b (Y k)|+f.p (Y k) ≤ 0.51044 := by
  have v := h.sep_dot i k iz
  have u := h.sep_dot j k jz
  rw [f.dot,h.pi0,h.bi,h.ci] at v
  rw [f.dot,h.pj0,h.bj,h.cj] at u
  rcases le_total 0 (f.b (Y k)) with b|b
  · rw [abs_of_nonneg b]
    exact le_of_mul_le_mul_left (by linarith only [u]) f.pos
  · rw [abs_of_nonpos b]
    exact le_of_mul_le_mul_left (by linarith only [v]) f.pos
theorem inside (iz : i ≠ k) (jz : j ≠ k) (pz : 0 ≤ f.p (Y k)) :
    CapData (f.p (Y k)) (f.b (Y k)) (f.c (Y k)) (f.width (Y k)) := by
  apply capData pz _ (h.bound iz jz) f.ratio (f.circle (h.hy.1.2 k))
  by_contra! e
  have u := mul_lt_mul_of_pos_left e f.pos
  apply h.none
  refine ⟨k,h.close _ _ iz ?_,h.close _ _ jz ?_⟩
  · nlinarith only [h.di k,f.hi,u,mul_le_mul_of_nonneg_left (le_abs_self (f.b (Y k))) f.pos.le]
  · nlinarith only [h.dj k,f.hi,u,mul_le_mul_of_nonneg_left (neg_le_abs (f.b (Y k))) f.pos.le]
theorem widths (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l)
    (kl : k ≠ l) (bk : f.b (Y k) < 0) (e : f.b (Y k)*f.b (Y l) < 0) :
    f.width (Y k)+f.width (Y l) ≤ 0.98854 := by
  have bl : 0 < f.b (Y l) := pos_of_mul_neg_right e bk.le
  have u := Two.disjoint31 h.hy h.sep ik jl ij.symm jk il.symm kl.symm
  have t := sq_nonneg (chord Y i k-chord Y j l)
  have g : (|f.b (Y k)|+f.p (Y k))+(|f.b (Y l)|+f.p (Y l)) ≤ 0.98854 := by
    rw [abs_of_neg bk,abs_of_pos bl]
    apply le_of_mul_le_mul_left _ f.pos
    nlinarith only [t,h.di k,h.dj l,f.hi, pow_le_pow_left₀ (by norm_num) u.le 2]
  unfold Chart.width
  have b := h.bound ik jk
  have c := h.bound il jl
  simp only [max_def]; split_ifs <;> linarith
theorem other (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (a : CapData (f.p (Y k)) (f.b (Y k)) (f.c (Y k)) (f.width (Y k)))
    (bk : f.b (Y k) < 0) (ck : 0 < f.c (Y k)) (pl : 0 ≤ f.p (Y l)) :
    f.c (Y l) < 0 ∧ K*f.b (Y l)+f.c (Y l) < K*f.b (Y k)+f.c (Y k) := by
  have b := h.inside il jl pl
  have w := h.widths ij ik jk il jl kl bk
  have n : f.c (Y l) < 0 := by
    by_contra! e
    have q := h.sep_dot k l kl
    rw [f.dot] at q
    linarith only [q,mul_lt_mul_of_pos_left (same a b ck e w) f.pos,
      mul_nonneg f.pos.le (mul_nonneg (mul_nonneg f.ratio.1 a.pl) pl)]
  exact ⟨n,opposite a b bk ck n w⟩
end Position
end
end T31.Neighbor
