module
public import T31.Angular13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix.G13
open Speed
open Face (Interval Jet Branch Δ)
noncomputable section

def span (n : ℕ) :=
  mx (Nat.sub (at64 n 0) (iv n 4).l) (Nat.sub (iv n 4).h (at64 n 0))
def err (p h : ℕ) := above (Nat.mul (Nat.sub p C) (Nat.mul h h)) 800000000000000000000
def loss (n : ℕ) (p : Mark) := err p.code (span n)

structure Track (n : ℕ) (i : Branch) (X : Interval) (a : ℝ) : Prop where
  knot : Knot n i a
  tip : X.tip a
  smooth : ∀ r ∈ X.pts, i.At r
  valid : ∀ r ∈ X.pts, 0<r ∧ (Jet.dot.v r)^2 < 1
  data : ∀ r ∈ X.pts, Data n i r

variable {i j k : Branch} {n l m : ℕ} {a : ℝ} {X : Interval}
theorem diff_le (i j : ℕ) : v i - v j ≤ w (i-j) := by
  rw [v,v,w,← sub_div,sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_right (cast_ge i j) pos.le

theorem Track.span (h : Track n i X a) : X.b-X.a ≤ w (G13.span n) := by
  have b := h.knot.coord
  have hx := (h.data X.a (Set.left_mem_Icc.mpr X.lt.le)).coord.1
  have hy := (h.data X.b (Set.right_mem_Icc.mpr X.lt.le)).coord.2
  rw [G13.span,max_eq]
  rcases h.tip with e|e
  · have l := diff_le (iv n 4).h (at64 n 0)
    rw [b,e] at l
    exact ((sub_le_sub hy le_rfl).trans l).trans (w_mono (le_max_right ..))
  · have l := diff_le (at64 n 0) (iv n 4).l
    rw [b,e] at l
    exact ((sub_le_sub le_rfl hx).trans l).trans (w_mono (le_max_left ..))

theorem err_round (p h : ℕ) :
    w (p-C) * (w h ^ 2 / 8) ≤ w (err p h) := by
  have t := div_hi ((p-C)*(h*h)) (show (0:ℕ)<800000000000000000000 by decide)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at t
  change _ ≤ w (above ((p-C)*(h*h)) 800000000000000000000)
  unfold w sc
  linarith only [t]

theorem Track.err (h : Track n i X a) (p : Mark) :
    X.err (v p.code) ≤ w (loss n p) := by
  have h0 : 0 ≤ w (p.code-C) := div_nonneg (Nat.cast_nonneg _) pos.le
  have f : v p.code ≤ w (p.code-C) := div_le_div_of_nonneg_right (cast_ge _ _) pos.le
  apply le_trans _ (err_round p.code (G13.span n))
  exact mul_le_mul (max_le h0 f) (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr X.lt.le) h.span 2) (by norm_num)) (by positivity) h0
end
end T31.Fix.G13
