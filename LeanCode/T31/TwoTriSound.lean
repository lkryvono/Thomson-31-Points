module
public import T31.TwoTri
public import T31.TwoTabSound
public import T31.TriAngles

@[expose] public section

/-! `triCheck` proves `Fan.TriData.Cert`. -/
noncomputable section
namespace T31.Two
open Finset Zonal

theorem rad_low {r : ℝ} (r0 : 0 < r) (r2 : r < 2) :
    (1024 * r + 128 * r^3 + 24 * r^5 + 5 * r^7) / 2048 ≤ r / √(4 - r^2) := by
  have p : 0 < 4 - r^2 := by nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr p)]
  have b : (1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048 * √(4 - r^2) ≤ 1 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt p.le]
    have e : ((1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048)^2 * (4 - r^2) =
        1 - (8960 * r^8 + 896 * r^10 + 140 * r^12 + 25 * r^14) / 2048^2 := by ring
    rw [e]
    have : 0 ≤ (8960 * r^8 + 896 * r^10 + 140 * r^12 + 25 * r^14) / 2048^2 := by positivity
    linarith
  calc _ = r * ((1024 + 128 * r^2 + 24 * r^4 + 5 * r^6) / 2048 * √(4 - r^2)) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left b r0.le
    _ = r := mul_one r

variable (D : TriDat)
def triR : Fan.TriData where
  m := coefs D.S D.m
  ρ l := (D.rho.getD l 0 : ℝ) / D.R
  e l := (D.e.getD l 0 : ℝ) / D.S
  f l := (D.f.getD l 0 : ℝ) / D.T
  g l := (D.g.getD l 0 : ℝ) / D.T
  z := (D.z : ℝ) / D.S
  c := (D.c : ℝ) / D.S
  w0 := (D.w0 : ℝ) / D.S
  w1 := (D.w1 : ℝ) / D.S

variable {D}

theorem uR (T0 : (0 : ℝ) < D.T) (l : ℕ) (a : ℤ) : (triR D).u l (a / 1000) = uI D a l / (1000 * D.T) := by
  simp only [Fan.TriData.u, triR, uI]; push_cast; field_simp

theorem wR (S0 : (0 : ℝ) < D.S) (a : ℤ) : (triR D).w (a / 1000) = wI D a / (1000 * D.S) := by
  simp only [Fan.TriData.w, triR, wI]; push_cast; field_simp

theorem one_at (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) (a μ : ℤ) (t : ℝ) :
    serD 0 (oneL D a μ) t = 2 * D.R * D.S * (1000 * D.T)^2 * ((triR D).one (a / 1000) t + (triR D).w (a / 1000) - μ / D.S) := by
  have s1 : ∑ l ∈ Icc 1 17, (triR D).ρ l * ((triR D).u l (a / 1000) * ((triR D).e l * P l t + (triR D).u l (a / 1000) / 2)) =
      (∑ l ∈ Icc 1 17, 2000 * D.T * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0) : ℝ) * P l t +
        D.S * ∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (uI D a l * uI D a l) : ℝ)) / (2 * D.R * D.S * (1000 * D.T)^2) := by
    rw [mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [uR T0]; simp only [triR]; field_simp; ring
  rw [Fan.TriData.one, s1, uR T0, wR S0, oneL, serD_tab, if_pos rfl]
  have s2 : ∑ l ∈ Icc 1 17, ((if l = 0 then (wI D a - 1000 * μ) * (2000 * D.R * (D.T * D.T)) - 60 * uI D a 0 * (D.R * D.S * (1000 * D.T))
        - D.S * sumI (tab 18 fun l => if l = 0 then 0 else D.rho.getD l 0 * (uI D a l * uI D a l))
      else -(2000 * D.T * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0))) : ℤ) : ℝ) * P l t =
      -∑ l ∈ Icc 1 17, 2000 * D.T * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0) : ℝ) * P l t := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
  have s3 : ∑ l ∈ Icc 1 17, ((if l = 0 then 0 else D.rho.getD l 0 * (uI D a l * uI D a l) : ℤ) : ℝ) =
      ∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (uI D a l * uI D a l) : ℝ) := by
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
  rw [s2]
  push_cast
  rw [sumI_tab, s3, if_pos rfl]
  generalize ∑ l ∈ Icc 1 17, 2000 * (D.T : ℝ) * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0) : ℝ) * P l t = A
  generalize ∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (uI D a l * uI D a l) : ℝ) = B
  field_simp; push_cast; ring

theorem two_at (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) (a a' : ℤ) (t : ℝ) :
    serD 0 (twoL D a a') t = D.R * D.S * (1000 * D.T)^2 * ((triR D).two (a / 1000) (a' / 1000) t -
      ((triR D).w (a / 1000) + (triR D).w (a' / 1000)) / 2) := by
  have s1 : ∑ l ∈ Icc 1 17, (triR D).ρ l * ((triR D).u l (a / 1000) * (triR D).u l (a' / 1000) * P l t) =
      (∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (uI D a l * uI D a' l) : ℝ) * P l t) / (D.R * (1000 * D.T)^2) := by
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [uR T0, uR T0]; simp only [triR]; field_simp
  rw [Fan.TriData.two, s1, wR S0, wR S0, twoL, serD_tab, if_pos rfl]
  have s2 : ∑ l ∈ Icc 1 17, ((if l = 0 then -((wI D a + wI D a') * (500 * D.R * (D.T * D.T)))
      else -(D.S * (D.rho.getD l 0 * (uI D a l * uI D a' l))) : ℤ) : ℝ) * P l t =
      -(D.S * ∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (uI D a l * uI D a' l) : ℝ) * P l t) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
  rw [s2]
  generalize ∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (uI D a l * uI D a' l) : ℝ) * P l t = A
  push_cast
  field_simp; ring

theorem rest_at (S0 : (0 : ℝ) < D.S) (c : ℤ) (t : ℝ) :
    serD 0 (restL D c) t = -(c + D.S * (triR D).lin t) := by
  rw [restL, serD_tab, if_pos rfl, Fan.TriData.lin, mul_sum]
  have : ∑ l ∈ Icc 1 17, ((if l = 0 then -c else -D.e.getD l 0 : ℤ) : ℝ) * P l t =
      -∑ l ∈ Icc 1 17, D.S * ((triR D).e l * P l t) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; simp only [triR]; push_cast; field_simp
  rw [this]; push_cast; ring

/-- The contribution of a plane is concave in its height. -/
theorem one_concave (rho0 : ∀ l ∈ Icc 1 17, 0 ≤ (triR D).ρ l) {θ p q s m : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hs : s = (1 - θ) * p + θ * q) :
    (1 - θ) * ((triR D).one p m + (triR D).w p) + θ * ((triR D).one q m + (triR D).w q) ≤ (triR D).one s m + (triR D).w s := by
  have us (l : ℕ) : (triR D).u l s = (1 - θ) * (triR D).u l p + θ * (triR D).u l q := by
    simp only [Fan.TriData.u, hs]; ring
  have w : (triR D).w s = (1 - θ) * (triR D).w p + θ * (triR D).w q := by simp only [Fan.TriData.w, hs]; ring
  have k : ∑ l ∈ Icc 1 17, (triR D).ρ l * ((triR D).u l s * ((triR D).e l * P l m + (triR D).u l s / 2)) ≤
      (1 - θ) * ∑ l ∈ Icc 1 17, (triR D).ρ l * ((triR D).u l p * ((triR D).e l * P l m + (triR D).u l p / 2)) +
      θ * ∑ l ∈ Icc 1 17, (triR D).ρ l * ((triR D).u l q * ((triR D).e l * P l m + (triR D).u l q / 2)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l hl => ?_
    rw [us]
    have := mul_nonneg (rho0 l hl) (mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg ((triR D).u l p - (triR D).u l q)))
    nlinarith only [this]
  rw [Fan.TriData.one, Fan.TriData.one, Fan.TriData.one, us 0, w]
  linarith

theorem oneOk_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) {a μ w v : ℤ} {c : List ℤ}
    (h : oneOk D a μ w v c = true) {t : ℝ} (h0 : (w:ℝ)/1000 ≤ t) (h1 : t ≤ v / 1000) :
    (μ : ℝ) / D.S < (triR D).one (a / 1000) t + (triR D).w (a / 1000) := by
  simp only [oneOk, Bool.and_eq_true, beq_iff_eq] at h
  have k := (Rel.lin D.X (oneL D a μ) leg).posOn hX (by norm_num) h.1 (x := t)
    (by push_cast; linarith) (by rw [h.2]; push_cast; linarith)
  rw [lin_leg _ (by rw [oneL, tab_length]; norm_num), one_at S0 T0 R0] at k
  have k := pos_of_mul_pos_right k (by norm_num)
  have k := pos_of_mul_pos_right k (by positivity)
  linarith

theorem twoOk_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) (T0 : (0 : ℝ) < D.T) (R0 : (0 : ℝ) < D.R) {a a' lo hi : ℤ} {c : List ℤ}
    (h : twoOk D a a' lo hi c = true) {t : ℝ} (h0 : (lo : ℝ) / 1000 ≤ t) (h1 : t ≤ hi / 1000) :
    ((triR D).w (a / 1000) + (triR D).w (a' / 1000)) / 2 < (triR D).two (a / 1000) (a' / 1000) t := by
  simp only [twoOk, Bool.and_eq_true, beq_iff_eq] at h
  have k := (Rel.lin D.X (twoL D a a') leg).posOn hX (by norm_num) h.1 (x := t)
    (by push_cast; linarith) (by rw [h.2]; push_cast; linarith)
  rw [lin_leg _ (by rw [twoL, tab_length]; norm_num), two_at S0 T0 R0] at k
  have k := pos_of_mul_pos_right k (by norm_num)
  have k := pos_of_mul_pos_right k (by positivity)
  linarith

/-- The cross terms are bilinear in the two heights. -/
theorem cross_box {p q s s' t : ℝ} (pq : p < q) (h0 : p ≤ s) (h1 : s ≤ q) (h0' : p ≤ s') (h1' : s' ≤ q)
    (a : ((triR D).w p + (triR D).w p) / 2 ≤ (triR D).two p p t) (b : ((triR D).w p + (triR D).w q) / 2 ≤ (triR D).two p q t)
    (c : ((triR D).w q + (triR D).w q) / 2 ≤ (triR D).two q q t) :
    ((triR D).w s + (triR D).w s') / 2 ≤ (triR D).two s s' t := by
  have bi : (triR D).two s s' t * (q - p)^2 = (q - s) * (q - s') * (triR D).two p p t + (q - s) * (s' - p) * (triR D).two p q t +
      (s - p) * (q - s') * (triR D).two p q t + (s - p) * (s' - p) * (triR D).two q q t := by
    simp only [Fan.TriData.two, neg_mul, mul_neg, ← neg_add, neg_inj, sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [Fan.TriData.u]; ring
  have x0 := mul_le_mul_of_nonneg_left a (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h1'))
  have x1 := mul_le_mul_of_nonneg_left b (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h0'))
  have x2 := mul_le_mul_of_nonneg_left b (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1'))
  have x3 := mul_le_mul_of_nonneg_left c (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h0'))
  have w : ((triR D).w s + (triR D).w s') / 2 * (q - p)^2 = (q - s) * (q - s') * (((triR D).w p + (triR D).w p) / 2) +
      (q - s) * (s' - p) * (((triR D).w p + (triR D).w q) / 2) + (s - p) * (q - s') * (((triR D).w p + (triR D).w q) / 2) +
      (s - p) * (s' - p) * (((triR D).w q + (triR D).w q) / 2) := by simp only [Fan.TriData.w]; ring
  have p0 : 0 < (q - p)^2 := by have := sub_pos.mpr pq; positivity
  refine le_of_mul_le_mul_right ?_ p0
  rw [w, bi]; linarith

theorem resid_pos (hX : D.X = 2 * D.H) {n : ℕ} {F : ℝ → ℝ} {a : PK} (rel : Rel D.X a F) {c hi : ℤ} {l : List ℤ}
    (h : posOn D.X D.H n a 1000 c l = true) (hl : last c l = hi) {r : ℝ} (h0 : (c : ℝ) / 1000 ≤ r) (h1 : r ≤ hi / 1000) : 0 < F r :=
  rel.posOn hX (by norm_num) h (by push_cast; linarith) (by rw [hl]; push_cast; linarith)

theorem nearOk_sound (hX : D.X = 2 * D.H) (S0 : (0 : ℝ) < D.S) {μ t k r0 : ℤ} {l : List ℤ} (h : nearOk D μ t k r0 l = true)
    {r : ℝ} (h0 : 0.519 ≤ r) (h1 : r ≤ r0 / 1000) (r2 : r < 2) :
    0 < (D.b : ℝ) / D.S + r⁻¹ + (triR D).lin (1 - r^2/2) + μ / D.S + D.c / D.S * (2 * (r / √(4 - r^2) * (t / 10000)) - 1) := by
  simp only [nearOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨k0, kt⟩, hp, hl⟩ := h
  have rr : 0 < r := by linarith
  have rel : Rel D.X (nearO (pk D.X) D μ k) fun x => nearO (at' x) D μ k :=
    (resid_rel D.X D.S _).add ((Rel.of D.X _).smul _)
  have a := resid_pos hX rel hp hl (r := r) (by push_cast; linarith) h1
  have e : nearO (at' r) D μ k = residO (at' r) D.S (restL D (D.b + μ - D.c)) +
      ((4398046511104 * k : ℤ) : ℝ) * ev [0, 0, 1024, 0, 128, 0, 24, 0, 5] r := rfl
  rw [e, residO_at r _ _ (by rw [restL, tab_length]; norm_num), rest_at S0] at a
  simp only [ev_cons, ev_nil] at a
  push_cast at a
  have k0' : (0 : ℝ) ≤ k := by exact_mod_cast k0
  have kt' : (10240000 * k : ℝ) ≤ D.c * t := by exact_mod_cast kt
  have rl := rad_low rr r2
  have m1 := mul_le_mul_of_nonneg_left rl (by positivity : (0 : ℝ) ≤ 2048 * k)
  have m2 := mul_le_mul_of_nonneg_right (by linarith : (2048 * k : ℝ) ≤ 2 * D.c * t / 10000) (div_nonneg rr.le (Real.sqrt_nonneg (4 - r^2)))
  have key : 0 < (D.S + r * (D.b + μ - D.c + D.S * (triR D).lin (1 - r^2/2)) + r * (2 * D.c * t / 10000 * (r / √(4 - r^2))) : ℝ) := by
    have := mul_le_mul_of_nonneg_left (m1.trans m2) rr.le
    nlinarith only [a, this]
  have : (D.b : ℝ) / D.S + r⁻¹ + (triR D).lin (1 - r^2/2) + μ / D.S + D.c / D.S * (2 * (r / √(4 - r^2) * (t / 10000)) - 1) =
      (D.S + r * (D.b + μ - D.c + D.S * (triR D).lin (1 - r^2/2)) + r * (2 * D.c * t / 10000 * (r / √(4 - r^2)))) / (r * D.S) := by
    generalize r / √(4 - r^2) = y
    field_simp; ring
  rw [this]; positivity

end T31.Two

-- The local theorem audit includes private lemmas.
