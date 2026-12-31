module
public import T31.QuadBox
public import T31.FaceAngle

@[expose] public section
noncomputable section
namespace T31.Quad

def rd (z : ℤ) := (z : ℝ) / scale
def Has (a : Box) (x : ℝ) := rd a.lo ≤ x ∧ x ≤ rd a.hi
variable {a b : Box} {x y : ℝ}
theorem spos : (0:ℝ) < scale := by norm_num [scale]
theorem rd_le {z w : ℤ} : rd z ≤ rd w ↔ z ≤ w := by
  rw [rd,rd,div_le_div_iff_of_pos_right spos]; norm_cast

@[simp] theorem rd_add (z w : ℤ) : rd (z+w) = rd z + rd w := by simp [rd,add_div]
@[simp] theorem rd_neg (z : ℤ) : rd (-z) = - rd z := by simp [rd,neg_div]
@[simp] theorem rd_sub (z w : ℤ) : rd (z-w) = rd z - rd w := by simp [rd,sub_div]
theorem down (n d : ℤ) (p : 0 < d) : ((n / d : ℤ) : ℝ) ≤ (n:ℝ) / d := by
  rw [le_div_iff₀ (by exact_mod_cast p)]
  exact_mod_cast (Int.ediv_mul_le n (ne_of_gt p))
theorem lowRel {z u v : ℤ} (h : z ≤ u*v) : rd (z / scale) ≤ rd u * rd v := by
  rw [rd,rd,rd,div_mul_div_comm, show ∀ a b c : ℝ, a/(b*c)=a/b/c by intros; ring]
  exact div_le_div_of_nonneg_right ((down _ _ (by decide : 0 < scale)).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast h) spos.le)) spos.le
theorem le_neg_comm {a b : ℝ} : a ≤ -b ↔ b ≤ -a := by constructor <;> intro h <;> linarith
theorem upRel {z u v : ℤ} (h : u*v ≤ z) : rd u * rd v ≤ rd (-(-z / scale)) := by
  rw [rd_neg, le_neg_comm, ← neg_mul]
  rw [← rd_neg]
  exact lowRel (by rw [neg_mul]; exact neg_le_neg h)

theorem has_pt (z : ℤ) : Has (pt z) (rd z) := ⟨le_rfl, le_rfl⟩
theorem has_num (n : ℕ) : Has (no_index (OfNat.ofNat n : Box)) (n : ℝ) := by
  have e : rd (Int.ofNat n * scale) = (n:ℝ) := by
    unfold rd
    change ((n:ℤ)*scale:ℤ) / (scale:ℝ) = _
    push_cast
    field_simp [spos.ne']
  rw [← e]
  exact has_pt _
theorem Has.add (h : Has a x) (g : Has b y) : Has (a+b) (x+y) := by
  change rd (a.lo+b.lo) ≤ _ ∧ _ ≤ rd (a.hi+b.hi)
  rw [rd_add,rd_add]
  exact ⟨add_le_add h.1 g.1,add_le_add h.2 g.2⟩
theorem Has.sub (h : Has a x) (g : Has b y) : Has (a-b) (x-y) := by
  change rd (a.lo-b.hi) ≤ _ ∧ _ ≤ rd (a.hi-b.lo)
  rw [rd_sub,rd_sub]
  exact ⟨sub_le_sub h.1 g.2,sub_le_sub h.2 g.1⟩
theorem Has.neg (h : Has a x) : Has (-a) (-x) := by
  change rd (-a.hi) ≤ _ ∧ _ ≤ rd (-a.lo)
  rw [rd_neg,rd_neg]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩
theorem Has.scaleL {l u r s t : ℝ} (h : l ≤ r ∧ r ≤ u)
    (a : s ≤ l*t ∧ l*t ≤ x) (b : s ≤ u*t ∧ u*t ≤ x) : s ≤ r*t ∧ r*t ≤ x := by
  rcases le_total 0 t with ht|ht
  · exact ⟨a.1.trans (mul_le_mul_of_nonneg_right h.1 ht),(mul_le_mul_of_nonneg_right h.2 ht).trans b.2⟩
  · exact ⟨b.1.trans (mul_le_mul_of_nonpos_right h.2 ht),(mul_le_mul_of_nonpos_right h.1 ht).trans a.2⟩
theorem Has.mul (h : Has a x) (g : Has b y) : Has (a*b) (x*y) := by
  unfold Has
  apply Has.scaleL h
  all_goals
    rw [mul_comm _ y]
    apply Has.scaleL g
  all_goals
    rw [mul_comm]
    constructor
    · apply lowRel
      simp only [min_le_iff]
      omega
    · apply upRel
      simp only [le_max_iff]
      omega

theorem Has.recPos (h : Has a x) (p : 0 < a.lo) : Has (recPos a) x⁻¹ := by
  have p' : 0 < rd a.lo := div_pos (by exact_mod_cast p) spos
  have t := p'.trans_le h.1
  have q : 0 < a.hi := p.trans_le (rd_le.mp (h.1.trans h.2))
  change rd ((scale*scale)/a.hi) ≤ _ ∧ _ ≤ rd (-(-(scale*scale)/a.lo))
  constructor
  · refine le_trans ?_ (inv_anti₀ t h.2)
    unfold rd
    refine le_trans (div_le_div_of_nonneg_right (down _ _ q) spos.le) ?_
    push_cast
    rw [inv_div]
    apply le_of_eq; field_simp [spos.ne',show (0:ℝ) < a.hi by exact_mod_cast q] <;> ring
  · refine le_trans (inv_anti₀ p' h.1) ?_
    rw [rd_neg,le_neg_comm]
    unfold rd
    refine le_trans (div_le_div_of_nonneg_right (down _ _ p) spos.le) ?_
    push_cast
    rw [inv_div]
    apply le_of_eq; field_simp [spos.ne',show (0:ℝ) < a.lo by exact_mod_cast p] <;> ring
end T31.Quad

-- The local theorem audit includes private lemmas.
