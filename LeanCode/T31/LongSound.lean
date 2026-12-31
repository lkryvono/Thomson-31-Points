module
public import T31.TwoSideSound
public import T31.LongPair
public import T31.LongSide

@[expose] public section
noncomputable section
namespace T31.Two
open Finset Zonal
open scoped RealInnerProductSpace
theorem longP_eq (W : List ℤ) {x y : ℝ} (hx : x = 1 - y / 2) (G : List (List ℤ)) (t : List ℕ) (k : ℕ) (a b : Poly)
    (ha : ev a y = 2 * Az k 0 x) (hb : ev b y = 2 * Az (k+1) 0 x) :
    ev (longP W k G t a b) y = ∑ j ∈ range G.length, (rowC (k+j) 0 (G.getD j []) W : ℝ) * (2 + 2 * Az (k+j) 0 x) +
      2^122 * ∑ j ∈ range G.length, (t.getD j 0 : ℝ) * (2 + 2 * Az (k+j) 0 x) := by
  induction G generalizing k a b t with
  | nil => simp [longP]
  | cons g G ih =>
    have q : (headL t : ℝ) = (t.getD 0 0 : ℝ) ∧ ∀ j, (tailL t).getD j 0 = t.getD (j+1) 0 := by cases t <;> simp [headL, tailL]
    rw [longP, ev_add, ev_smul, ev_add, ha, List.length_cons, sum_range_succ', sum_range_succ', ih (tailL t) (k+1) b _ hb ?_]
    · simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, ev_cons, ev_nil, Int.ofNat_eq_natCast, q.2]
      push_cast
      rw [q.1]
      simp only [show ∀ i, k + 1 + i = k + (i + 1) from fun i => by ring]
      ring
    · rw [ev_sub, ev_mul, ha, hb, show k + 1 + 1 = k + 2 by ring, Az, hx]
      simp only [ev_cons, ev_nil]; push_cast; ring

theorem long_eq {wS : List ℤ} (wide : wS.length ≤ 18) (w0 : wS.getD 0 0 = 0) {D : Node} {t : List ℕ} (ht : t.length ≤ D.G.length) (h : colsOK D = true) (g0 : (D.G.getD 0 []).getD 0 0 = 0) (x : ℝ) :
    ∑ l ∈ Icc 1 17, wv' wS l * ∑ k ∈ range (l+1), gN D l k^2 / wt l k * (2 + 2 * Az k 0 x) +
      2 * ∑ k ∈ range (17+1), tv t k * (2 + 2 * Az k 0 x) = ev (longP wS 0 D.G t [2] [2, -1]) (2 - 2 * x) / 2^161 := by
  have hL : D.L < 18 := by simp only [colsOK, Bool.and_eq_true, Nat.blt_eq] at h; exact h.1.1
  have hG : D.G.length ≤ 18 := by simp only [colsOK, Bool.and_eq_true, Nat.ble_eq] at h; exact h.1.2
  have hT : 2 * ∑ k ∈ range (17+1), tv t k * (2 + 2 * Az k 0 x) =
      2^122 * (∑ j ∈ range D.G.length, (t.getD j 0 : ℝ) * (2 + 2 * Az (0+j) 0 x)) / 2^161 := by
    rw [← sum_subset (range_subset_range.mpr hG) (fun k _ hk => by
      rw [tv, List.getD_eq_getElem?_getD, List.getElem?_eq_none (ht.trans (by simpa using hk))]; simp), mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [tv, zero_add]; ring
  rw [longP_eq wS (x := x) (by ring) D.G t 0 [2] [2, -1] (by simp [Az]) (by simp [Az]), add_div, hT]
  congr 1
  rw [sum_div]

  set M := max 18 D.G.length
  have a : ∀ l ∈ Icc 1 17, ∑ k ∈ range (l+1), gN D l k^2 / wt l k * (2 + 2 * Az k 0 x) =
      ∑ k ∈ range M, gN D l k^2 / wt l k * (2 + 2 * Az k 0 x) := fun l hl => by
    refine sum_subset (range_subset_range.mpr (by have := mem_Icc.mp hl; omega)) fun k _ hk => ?_
    have : coef l k = 0 := prod_eq_zero (mem_range.mpr (by simp at hk; omega) : l ∈ range k) (by simp [μ])
    have k0 : k ≠ 0 := by rintro rfl; simp at hk
    rw [wt, this, if_neg k0]; simp
  have b : ∀ f : ℕ → ℝ, ∑ l ∈ range 18, f l = (∑ l ∈ Icc 1 17, f l) + f 0 := fun f => by
    rw [sum_range_succ', range_eq_Ico, sum_Ico_add' (c := 1) (f := f)]; rfl
  rw [sum_congr rfl fun l hl => by rw [a l hl, mul_sum], sum_comm]
  symm
  refine (sum_subset (range_subset_range.mpr (le_max_right _ _)) fun j _ hj => ?_).trans (sum_congr rfl fun j _ => ?_)
  · rw [List.getD_eq_getElem?_getD (l := D.G), List.getElem?_eq_none (by simpa using hj), rowC_eq _ _ _ _ 18 wide]; simp
  · rw [rowC_eq _ _ _ _ 18 wide, b]
    have : ((wS.getD 0 0 : ℤ) : ℝ) = 0 := by exact_mod_cast w0
    rw [this]
    simp only [zero_add, zero_mul, add_zero, sum_mul, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [wv', gN]; ring

set_option maxHeartbeats 2400000 in
theorem long_sound {B : Series} (good : B.OK) {D : Node} {t : List ℕ} {E d a : ℤ} {l : List ℤ} (g0 : (D.G.getD 0 []).getD 0 0 = 0)
    (h : longOK B.W B.S (B.P.headD 0) (sumI B.P) D t E d a l = true) (a0 : 0 < a) {Xm : ℝ} (hX : ((a : ℝ) / d)^2 ≤ 2 - 2 * Xm) :
    LongOk 17 B.p (gN D) (wv' B.W) (tv t) (D.lam / 2^60) (D.h / D.N) (D.σ / D.N) (D.m / 2^60) Xm (E / 2^20) := by
  simp only [longOK, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨c, ht, s0, N0, d0, hl, pos⟩ := h
  intro x x0 x1
  have N0' : (0 : ℝ) < D.N := by exact_mod_cast N0
  have s0' : (0 : ℝ) < D.σ := by exact_mod_cast s0
  have d0' : (0 : ℝ) < d := by exact_mod_cast d0
  have a0' : (0 : ℝ) < a := by exact_mod_cast a0
  have S0 : (0 : ℝ) < B.S := by exact_mod_cast good.pos
  set v := √(2 - 2*x) with hv
  have r0 : 0 ≤ 2 - 2*x := (sq_nonneg _).trans (hX.trans (by linarith))
  have v2 : v^2 = 2 - 2*x := Real.sq_sqrt r0
  have va : (a : ℝ) / d ≤ v := Real.le_sqrt_of_sq_le (hX.trans (by linarith))
  have vu : v ≤ 2 := by rw [hv, Real.sqrt_le_left (by norm_num)]; linarith
  have vp : 0 < v := lt_of_lt_of_le (by positivity) va
  have p := posCuts_sound _ d0 a l pos (x := v) (by rwa [div_le_iff₀' d0'] at va) (by
    have : (2 * d : ℝ) ≤ last a l := by exact_mod_cast hl
    nlinarith)
  have ce := long_eq good.width good.zero ht c g0 x
  rw [← v2] at ce
  have s1 : ∑ l ∈ range (17+1), B.p l = (sumI B.P : ℝ) / B.S := by
    rw [sumI_eq, good.len, sum_div]; rfl
  have p0 : B.p 0 = (B.P.headD 0 : ℤ) / B.S := by unfold Series.p coefs; cases B.P <;> rfl
  rw [s1, p0, U]
  simp only [longPoly, ev_add, ev_odd, ev_smul, ev_cons, ev_nil] at p
  push_cast at p
  set C := ev (longP B.W 0 D.G t [2] [2, -1]) (v^2) with hC
  have q : ∀ A B X Y Z e : ℝ, X + 2 * Y = Z → e ≤ A + B - 1/2 * Z → e + Y ≤ A + B - 1/2 * X := fun _ _ _ _ _ _ h h' => by linarith
  refine q _ _ _ _ _ _ ce ?_
  have k : 0 < (B.S * 1000000 * D.σ * 2^162 * v : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ k
  rw [← sub_nonneg]
  refine le_of_lt (lt_of_lt_of_eq p ?_)
  field_simp
  ring

end T31.Two

-- The local theorem audit includes private lemmas.
