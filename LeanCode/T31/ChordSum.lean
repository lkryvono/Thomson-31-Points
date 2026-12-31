module
public import T31.ChordQ

@[expose] public section
namespace T31.Face.Chord
noncomputable section
open Real Jet
def d (r x y : ℝ) := 1+dot.v r-x-y
def p1 (r x y : ℝ) := 1-(x+y)*(1+dot.v r+r^2)/(1+dot.v r)^2
def da (r x y : ℝ) := -(d r x y)*(dot.v r-x*y)
def daSq (x y : ℝ) := ((1-x)*(1-y))^2/4
variable {r x y : ℝ}

theorem qs_eq (hr : 0 < r) (hz : (dot.v r)^2 < 1) :
    qs r x y = p1 r x y + (r^2*da r x y)/(1+dot.v r)/Δ (dot.v r) x y := by
  have hb : 0 < b r := pos_of_mul_pos_right (show 0 < r*b r by rw [← b_id]; exact sub_pos.mpr hz) hr.le
  have hf : 0 < 1+dot.v r := by nlinarith [sq_nonneg (1+dot.v r)]
  have he : b r = r*(1+dot.v r)/2 := by simp only [b,dot]; ring
  have s : p r x y + p r y x = -r*(x+y)/(1+dot.v r) := by
    unfold p
    rw [he]
    field_simp
    simp only [dot]
    ring
  have a : -r*(x+y)/b r - (p r x y + p r y x)*(bp r/b r) = p1 r x y - 1 := by
    rw [s,p1,he]
    field_simp
    simp only [bp,dot]
    ring
  have c : r + (p r x y + p r y x) = r*d r x y/(1+dot.v r) := by
    rw [s,d]; field_simp; ring
  calc
    _ = 1 + (-r*(x+y)/b r - (p r x y + p r y x)*(bp r/b r)) -
          (r + (p r x y + p r y x))*h r x y := by
      unfold qs qi qj
      rw [h_swap]
      ring
    _ = _ := by rw [a,c,h,da]; ring

theorem da_le (r x y : ℝ) : da r x y ≤ daSq x y := by
  unfold da daSq d
  linarith only [sq_nonneg (2*(1+dot.v r-x-y)-(1-x)*(1-y))]

theorem qs_upper (hr : 0 < r) (hz : (dot.v r)^2 < 1) (g : 0 < Δ (dot.v r) x y)
    {A B : ℝ} (ha : da r x y ≤ A) (hb : daSq x y ≤ B) :
    qs r x y ≤ p1 r x y + (r^2*max 0 (min A B))/(1+dot.v r)/Δ (dot.v r) x y := by
  have hf : 0 < 1+dot.v r := by nlinarith [sq_nonneg (1+dot.v r)]
  rw [qs_eq hr hz]
  exact add_le_add_right (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((le_min ha ((da_le r x y).trans hb)).trans
      (le_max_right ..)) (sq_nonneg r)) hf.le) g.le) _

theorem perturb {w m e : ℝ} (hw : |w-m| ≤ e) (q : ℝ) :
    (w-m)*q ≤ e*|q| :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg q))

theorem angular_bound (i j k : Branch) (hr : 0 < r) (hz : (dot.v r)^2 < 1)
    (g : 0 < Δ (dot.v r) x y) {m e A B : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (hi : |i.w-m| ≤ e) (hj : |j.w-m| ≤ e) (hk : |k.w-m| ≤ e)
    (ha : qs r x y ≤ A) (hb : |qi r x y| + |qj r x y| + |qj r y x| ≤ B) :
    (Branch.angular i j k x y).dd r ≤ (m*A + e*B) / Den r x y := by
  rw [angular_dd i j k hr.ne' hz g]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have f := mul_le_mul_of_nonneg_left ha hm
  unfold qs at f
  linarith only [f, mul_le_mul_of_nonneg_left hb he, perturb hi (qi r x y),
    perturb hj (qj r x y), perturb hk (qj r y x)]
end
end T31.Face.Chord
