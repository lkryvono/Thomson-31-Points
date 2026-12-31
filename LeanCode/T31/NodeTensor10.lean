module
public import T31.NodeTest9
@[expose] public section
namespace T31.Node
open T31.Face
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
abbrev Vector10 := ℕ → ℝ
abbrev Grid10 := ℕ → ℕ → ℕ → ℝ
abbrev Pair10 := ℕ → ℕ → ℝ
def mean1 (p : ℝ) (u : Vector10) (i : ℕ) := lerp p (u i) (u (i+1))
def mean2 (q r : ℝ) (v : Pair10) (j k : ℕ) :=
  lerp q (lerp r (v j k) (v j (k+1))) (lerp r (v (j+1) k) (v (j+1) (k+1)))

theorem bilinear10 (p q r : ℝ) (u : Vector10) (v : Pair10) (i j k : ℕ) :
    lerp3 p q r (fun x y z => u x * v y z) i j k = mean1 p u i * mean2 q r v j k := by
  simp only [lerp3,mean1,mean2,lerp]
  ring

theorem bimean10 (p q r : ℝ) (v : Pair10) (i j k : ℕ) :
    lerp3 p q r (fun _ y z => v y z) i j k = mean2 q r v j k := lerp_same p _

theorem subtract10 (p q r : ℝ) (v w : Grid10) (i j k : ℕ) :
    lerp3 p q r (fun x y z => v x y z - w x y z) i j k =
    lerp3 p q r v i j k - lerp3 p q r w i j k := by
  simp only [lerp3,lerp]
  ring

theorem covariance1 {p a b x y A D : ℝ} (t : p ∈ I01)
    (u : |b-a| ≤ A) (v : |y-x| ≤ D) :
    lerp p (a*x) (b*y) ≤ lerp p a b * lerp p x y + A*D/4 := by
  have h := mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
  rw [← abs_mul] at h
  have z : 0 ≤ A*D := (abs_nonneg _).trans h
  have s : 0 ≤ p*(1-p) := mul_nonneg t.1 (sub_nonneg.mpr t.2)
  have f : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have l := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) s).trans
    (mul_le_mul_of_nonneg_right f z)
  unfold lerp
  linarith only [l]

theorem lerp_delta {p a b x y D : ℝ} (t : p ∈ I01) (u : |x-a| ≤ D) (v : |y-b| ≤ D) :
    |lerp p x y - lerp p a b| ≤ D := by
  rw [show lerp p x y - lerp p a b = lerp p (x-a) (y-b) by unfold lerp;ring,abs_le]
  rw [abs_le] at u v
  exact ⟨lerp_ge t u.1 v.1,(lerp_mono t u.2 v.2).trans_eq (lerp_same _ _)⟩

def Change10 (v : Grid10) (i j k : ℕ) (D : ℝ) :=
  ∀ y z : ℕ, (y=j ∨ y=j+1) → (z=k ∨ z=k+1) → |v (i+1) y z-v i y z| ≤ D

theorem covariance10 {p q r : ℝ} {a : Vector10} {v : Grid10} {i j k : ℕ} {A D : ℝ}
    (t : p ∈ I01) (h : q ∈ I01) (s : r ∈ I01)
    (u : |a (i+1)-a i| ≤ A) (w : Change10 v i j k D) :
    lerp3 p q r (fun x y z => a x * v x y z) i j k ≤
      mean1 p a i * lerp3 p q r v i j k + A*D/4 := by
  have v0 : |mean2 q r (v (i+1)) j k - mean2 q r (v i) j k| ≤ D :=
    lerp_delta h
      (lerp_delta s (w _ _ (.inl rfl) (.inl rfl)) (w _ _ (.inl rfl) (.inr rfl)))
      (lerp_delta s (w _ _ (.inr rfl) (.inl rfl)) (w _ _ (.inr rfl) (.inr rfl)))
  refine le_trans (le_of_eq ?_) (covariance1 t u v0)
  simp only [lerp3,lerp]
  ring

-- Either the interpolated first factor or the interpolated second
-- factor may be negative. Each version requires only two signs.
theorem product10 {x y a b : ℝ} (l : 0 ≤ x) (m : x ≤ a) (n : 0 ≤ b) (e : y ≤ b) :
    x*y ≤ a*b :=
  (mul_le_mul_of_nonneg_left e l).trans (mul_le_mul_of_nonneg_right m n)

theorem product10' {x y a b : ℝ} (l : 0 ≤ y) (m : x ≤ a) (n : 0 ≤ a) (e : y ≤ b) :
    x*y ≤ a*b :=
  (mul_le_mul_of_nonneg_right m l).trans (mul_le_mul_of_nonneg_left e n)

end
end T31.Node
