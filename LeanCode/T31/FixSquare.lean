module
public import T31.FixMul
public import T31.NetBox4

@[expose] public section
namespace T31.One.Lane.Fix
open Cert
noncomputable section
set_option maxHeartbeats 850000
variable {a b : I} {x y : ℝ} {m n : ℕ}

theorem E.sub (u : E a x m) (v : E b y n) (sm : m+n ≤ 10^44 := by decide) :
    E (subI a b) (x-y) (m+n) :=
  by rw [sub_eq_add_neg]; exact u.add (v.neg (by omega)) sm

theorem val_big (z : ℕ) : val (big+z) = (z:ℝ)/scale := by
  rw [val,Nat.cast_add,add_sub_cancel_left]

theorem val_mono : Monotone val := by
  intro l r e
  exact div_le_div_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr e) le_rfl) scale_pos.le

theorem E.iv (l h : ℕ) (u : (l:ℝ)/scale ≤ x) (v : x ≤ (h:ℝ)/scale)
    (b : |x| ≤ (m:ℝ)) : E (Cert.iv l h) x m := by
  exact ⟨⟨by change val (big+l) ≤ x;rwa [val_big],by change x ≤ val (big+h);rwa [val_big]⟩,b⟩

theorem E.cst (m : ℕ) : E (Cert.cst (m*unit)) (m:ℝ) m := by
  have p : (↑(m*unit):ℝ)/scale = (m:ℝ) := by
    rw [Nat.cast_mul,show (unit:ℝ)=scale by norm_num [scale,unit],mul_div_cancel_right₀ _ scale_pos.ne']
  exact E.iv _ _ p.le p.ge (abs_of_nonneg (Nat.cast_nonneg _)).le

theorem bounds_mag (u : Enc a x) :
    (↑((a.l-big)+(big-a.h)):ℝ) ≤ |x| * scale ∧ |x| * scale ≤ (mag2 a:ℝ) := by
  have h : a.l ≤ a.h := by
    have e := u.lo.trans u.hi
    rw [val,val,div_le_div_iff_of_pos_right scale_pos,sub_le_sub_iff_right] at e
    exact Nat.cast_le.mp e
  obtain ⟨l,r⟩ := u
  unfold val at l r
  rw [div_le_iff₀ scale_pos] at l
  rw [le_div_iff₀ scale_pos] at r
  rw [show |x| * scale = |x*scale| by rw [abs_mul,abs_of_pos scale_pos]]
  constructor
  · rcases le_total big a.l with e|e
    · rw [Nat.sub_eq_zero_of_le (e.trans h),add_zero,Nat.cast_sub e]
      exact l.trans (le_abs_self _)
    rw [Nat.sub_eq_zero_of_le e,zero_add]
    rcases le_total big a.h with t|t
    · rw [Nat.sub_eq_zero_of_le t,Nat.cast_zero];exact abs_nonneg _
    rw [Nat.cast_sub t]
    exact (by linarith only [r] : (big:ℝ)-a.h ≤ -(x*scale)).trans (neg_le_abs _)
  · unfold mag2
    rw [max_val,Nat.cast_max,abs_le]
    constructor
    · have h := (sub_up big a.l).trans (le_max_left _ (((a.h-big:ℕ):ℝ)))
      exact neg_le.mp ((show -(x*scale) ≤ (big:ℝ)-a.l by linarith only [l]).trans h)
    exact r.trans ((sub_up a.h big).trans (le_max_right ..))

theorem Enc.sq (u : Enc a x) : Enc (square a) (x^2) := by
  let l := (a.l-big)+(big-a.h)
  let h := mag2 a
  obtain ⟨p,q⟩ := bounds_mag u
  have ep : (l:ℝ)*(l:ℝ) ≤ x^2*scale^2 := by
    rw [← _root_.sq,← sq_abs x,← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) p 2
  have eq : x^2*scale^2 ≤ (h:ℝ)*(h:ℝ) := by
    rw [← _root_.sq,← sq_abs x,← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) scale_pos.le) q 2
  constructor
  · change val (big+l*l/unit) ≤ x^2
    rw [val_big,div_le_iff₀ scale_pos]
    have w := floor_le (l*l) unit
    rw [Nat.cast_mul,show (unit:ℝ)=scale by norm_num [scale,unit]] at w
    apply le_of_mul_le_mul_right _ scale_pos
    linarith only [ep,w]
  · change x^2 ≤ val (big+(h*h+(unit-1))/unit)
    rw [val_big,le_div_iff₀ scale_pos]
    have w := le_ceil (h*h) unit (by decide)
    rw [Nat.cast_mul,show (unit:ℝ)=scale by norm_num [scale,unit]] at w
    apply le_of_mul_le_mul_right _ scale_pos
    linarith only [eq,w]

theorem E.sq (u : E a x m) : E (square a) (x^2) (m^2) := by
  refine ⟨u.toEnc.sq,?_⟩
  rw [abs_pow,Nat.cast_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) u.cap _
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
