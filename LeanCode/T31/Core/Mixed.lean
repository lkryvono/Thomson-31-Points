module
public import T31.Interval16

@[expose] public section
namespace T31.Fix
open Speed
noncomputable section

def J.m (x y : J) := mk (x.i.m y.i) (x.ok && y.ok &&
  Nat.blt 0 (raw x.i.l y.i.l) && Nat.blt 0 (raw x.i.l y.i.h) &&
  Nat.blt 0 (raw x.i.h y.i.l) && Nat.blt 0 (raw x.i.h y.i.h))

theorem min_eq (a b : ℕ) : mn a b = min a b := by
  change a-(a-b) = min a b
  omega
theorem max_eq (a b : ℕ) : mx a b = max a b := by
  change a+(b-a) = max a b
  omega

theorem four_prod {l h a b c d x y : ℝ} (ax : a ≤ x) (bx : x ≤ b) (cy : c ≤ y) (dy : y ≤ d)
    (ac : l ≤ a*c ∧ a*c ≤ h) (ad : l ≤ a*d ∧ a*d ≤ h)
    (bc : l ≤ b*c ∧ b*c ≤ h) (bd : l ≤ b*d ∧ b*d ≤ h) :
    l ≤ x*y ∧ x*y ≤ h := by
  have move : ∀ t : ℝ, l ≤ t*c ∧ t*c ≤ h → l ≤ t*d ∧ t*d ≤ h → l ≤ t*y ∧ t*y ≤ h := by
    intro t tc td
    rcases le_total 0 t with s|s
    · exact ⟨tc.1.trans (mul_le_mul_of_nonneg_left cy s),(mul_le_mul_of_nonneg_left dy s).trans td.2⟩
    · exact ⟨td.1.trans (mul_le_mul_of_nonpos_left dy s),(mul_le_mul_of_nonpos_left cy s).trans tc.2⟩
  have e := move a ac ad
  have f := move b bc bd
  rcases le_total 0 y with t|t
  · exact ⟨e.1.trans (mul_le_mul_of_nonneg_right ax t),(mul_le_mul_of_nonneg_right bx t).trans f.2⟩
  · exact ⟨f.1.trans (mul_le_mul_of_nonpos_right bx t),(mul_le_mul_of_nonpos_right ax t).trans e.2⟩

theorem prod_range {l h a b : ℕ} (p : 0 < raw a b) (lo : l ≤ raw a b) (hi : raw a b ≤ h) :
    v (l / S) ≤ v a*v b ∧ v a*v b ≤ v (above h S) := by
  refine ⟨(mono (Nat.div_le_div_right lo)).trans (prod_lo p),(prod_hi ..).trans (mono ?_)⟩
  exact Nat.div_le_div_right (Nat.add_le_add_right hi _)

theorem Mem.mul {x y : J} {a b : ℝ} (hx : Mem x a) (hy : Mem y b) : Mem (x.m y) (a*b) := by
  intro o
  simp only [J.m,Bool.and_eq_true,Nat.blt_eq] at o
  obtain ⟨⟨⟨⟨⟨e,f⟩,h1⟩,h2⟩,h3⟩,h4⟩ := o
  obtain ⟨l,u⟩ := hx e
  obtain ⟨k,t⟩ := hy f
  simp only [Fits,J.m,I.m,min_eq,max_eq]
  refine four_prod l u k t (prod_range h1 ?_ ?_) (prod_range h2 ?_ ?_)
    (prod_range h3 ?_ ?_) (prod_range h4 ?_ ?_) <;> omega
end
end T31.Fix
