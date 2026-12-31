module
public import T31.TriEnergy

@[expose] public section
namespace T31.Fan
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000

theorem slope_lower {v L d x : ℝ} (hd : 0 < d - v^2) (hx : 0 ≤ x) (le : x ≤ v)
    (hL : 0 ≤ L) (test : L^2 * (d - x^2) ≤ x^2) : L ≤ v / √(d-v^2) := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hd)]
  have vv := pow_le_pow_left₀ hx le 2
  have cmp : (L*√(d-v^2))^2 ≤ v^2 := by
    rw [mul_pow,Real.sq_sqrt hd.le]
    exact (mul_le_mul_of_nonneg_left (by linarith : d-v^2 ≤ d-x^2) (sq_nonneg L)).trans (test.trans vv)
  nlinarith
theorem slopeR_low {r : ℝ} (a : 0.519 ≤ r) (b : r ≤ 1.063) : 0.2686 ≤ slopeR r :=
  slope_lower (by nlinarith) (by norm_num) a (by norm_num) (by norm_num)
theorem slopeH_low {s : ℝ} (a : 0.845 ≤ s) (b : s^2 < 1) : 1.58 ≤ slopeH s :=
  slope_lower (by linarith) (by norm_num) a (by norm_num) (by norm_num)

theorem at_side {l v n : V} {s : ℝ} (hl : ‖l‖ = 1) (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (a : 0.519 ≤ ‖l-v‖) (b : ‖l-v‖ ≤ 1.063) (s0 : 0.845 ≤ s) (nl : ⟪n,l⟫ = s) (nv : ⟪n,v⟫ = s) :
    ⟪l,v⟫ ^ 2 < 1 ∧ ⟪l,n⟫ ^ 2 < 1 ∧
    ⟪hat l n,hat l v⟫ = slopeR ‖l-v‖ * slopeH s ∧ 0.42 ≤ ⟪hat l n,hat l v⟫ ∧
    (0.925 < s → 0.65 ≤ ⟪hat l n,hat l v⟫) := by
  have r := norm_sub_sq_real l v
  rw [hl,hv] at r
  have vv : ⟪l,v⟫ ^ 2 < 1 := by
    have t : 0 ≤ ⟪l,v⟫ := by nlinarith
    have u : ⟪l,v⟫ < 1 := by nlinarith
    nlinarith
  have s1 : s^2 < 1 := by
    have h := real_inner_le_norm n (l+v)
    rw [inner_add_right,nl,nv,hn,one_mul] at h
    have g := norm_add_sq_real l v
    rw [hl,hv] at g
    nlinarith [norm_nonneg (l+v)]
  have ln : ⟪l,n⟫ = s := by rw [real_inner_comm,nl]
  have nn : ⟪l,n⟫ ^ 2 < 1 := by rwa [ln]
  have angle : ⟪hat l n,hat l v⟫ = slopeR ‖l-v‖ * slopeH s := by
    have h := hat_inner hl hn hv nn vv
    have nr : 0 < ‖l-v‖ := by linarith
    have hw : 0 < 4 - ‖l-v‖^2 := by nlinarith
    have hq : √(1 - ⟪l,v⟫ ^ 2) = ‖l-v‖ * √(4 - ‖l-v‖^2) / 2 := by
      apply (pow_left_inj₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).mp
      rw [Real.sq_sqrt (by linarith),div_pow,mul_pow,Real.sq_sqrt hw.le,r]
      ring
    rw [ln,nv,hq] at h
    have ht : 0 < 1-s^2 := by linarith
    unfold slopeR slopeH
    field_simp
    apply (mul_left_cancel₀ nr.ne')
    linear_combination 2 * h - s * r
  refine ⟨vv,nn,angle,?_,?_⟩
  · rw [angle]
    exact le_trans (by norm_num : (0.42:ℝ) ≤ 0.2686 * 1.58)
      (mul_le_mul (slopeR_low a b) (slopeH_low s0 s1) (by norm_num) (by linarith [slopeR_low a b]))
  · intro hs
    have h : 2.43 ≤ slopeH s := slope_lower (by linarith) (by norm_num) hs.le (by norm_num) (by norm_num)
    rw [angle]
    exact le_trans (by norm_num : (0.65:ℝ) ≤ 0.2686 * 2.43)
      (mul_le_mul (slopeR_low a b) h (by norm_num) (by linarith [slopeR_low a b]))

theorem apart31 {a b c p q r : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) {x y z s : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z)
    (e : x • a + y • b + z • c = 0)
    (pa : 0.42 ≤ ⟪p,a⟫) (pb : 0.42 ≤ ⟪p,b⟫) (qb : 0.42 ≤ ⟪q,b⟫) (qc : 0.42 ≤ ⟪q,c⟫)
    (rc : 0.42 ≤ ⟪r,c⟫) (ra : 0.42 ≤ ⟪r,a⟫)
    (pa' : 0.925 < s → 0.65 ≤ ⟪p,a⟫) (pb' : 0.925 < s → 0.65 ≤ ⟪p,b⟫) : s ≤ 0.925 ∧ ⟪p,q⟫ ≤ 0.44 := by
  have low {v n : V} (hv : ‖v‖ = 1) (hn : ‖n‖ = 1) (h1 : 0.42 ≤ ⟪n,v⟫) (h2 : 0.42 ≤ ⟪n,c⟫) :
      -0.6472 ≤ ⟪v,c⟫ := by
    have h := real_inner_le_norm n (v + c)
    rw [hn,one_mul,inner_add_right] at h
    have g := norm_add_sq_real v c
    rw [hv,hc] at g
    nlinarith only [h,g,h1,h2,norm_nonneg (v+c)]
  have zl : z ≤ 0.6472 * (x+y) := by
    have h := congrArg (fun v => ⟪v,c⟫) e
    simp only [inner_add_left,real_inner_smul_left,inner_zero_left,real_inner_self_eq_norm_sq,hc] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left (low ha hr ra rc) x0.le,mul_le_mul_of_nonneg_left (low hb hq qb qc) y0.le]
  have h := congrArg (fun v => ⟪p,v⟫) e
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at h
  constructor
  · by_contra! h'
    have hh := (abs_le.mp (abs_real_inner_le_norm p c)).1
    rw [hp,hc] at hh
    nlinarith only [h,zl,x0,y0,mul_le_mul_of_nonneg_left (pa' h') x0.le,
      mul_le_mul_of_nonneg_left (pb' h') y0.le,mul_le_mul_of_nonneg_left hh z0.le]
  · have pc : ⟪p,c⟫ ≤ -0.648 := by
      apply le_of_mul_le_mul_left _ z0
      nlinarith only [h,zl,x0,y0,mul_le_mul_of_nonneg_left pa x0.le,mul_le_mul_of_nonneg_left pb y0.le]
    have w := real_inner_le_norm (q-p) c
    rw [hc,mul_one,inner_sub_left] at w
    have g := norm_sub_sq_real q p
    rw [hp,hq,real_inner_comm] at g
    nlinarith only [w,g,pc,qc,norm_nonneg (q-p)]

theorem normal_range {l p q : V} {s t : ℝ} (hl : ‖l‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ps : ⟪p,l⟫ = s) (qt : ⟪q,l⟫ = t) (s0 : 0.845 ≤ s) (s1 : s ≤ 0.925)
    (t0 : 0.845 ≤ t) (t1 : t ≤ 0.925) (up : ⟪hat l p,hat l q⟫ ≤ 0.44) :
    0.39 ≤ ⟪p,q⟫ ∧ ⟪p,q⟫ ≤ 0.94 := by
  constructor
  · have h := real_inner_le_norm (p+q) l
    rw [hl,mul_one,inner_add_left,ps,qt] at h
    have g := norm_add_sq_real p q
    rw [hp,hq] at g
    nlinarith
  · rw [real_inner_comm] at ps qt
    have e := hat_inner hl hp hq (by rw [ps]; nlinarith) (by rw [qt]; nlinarith)
    rw [ps,qt] at e
    have u := mul_le_mul_of_nonneg_right up (mul_nonneg (Real.sqrt_nonneg (1-s^2)) (Real.sqrt_nonneg (1-t^2)))
    have v := sq_nonneg (√(1-s^2)-√(1-t^2))
    rw [sub_sq,Real.sq_sqrt (by nlinarith),Real.sq_sqrt (by nlinarith)] at v
    nlinarith only [v,e,u,sq_nonneg (s-t),pow_le_pow_left₀ (by linarith : 0 ≤ s) s1 2,
      pow_le_pow_left₀ (by linarith : 0 ≤ t) t1 2]
end T31.Fan

-- The local theorem audit includes private lemmas.
