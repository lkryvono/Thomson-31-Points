module
public import T31.TwoNormal

@[expose] public section
noncomputable section
namespace T31.Two
open Finset Zonal
open scoped RealInnerProductSpace ComplexConjugate

/-- The cost of the shifts, `x j` are the cosines of the azimuth differences. -/
def longN (N : ℕ) (g : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ∑ l ∈ Icc 1 N, ρ l * ∑ k ∈ range (l+1), g l k^2 / wt l k * (2 + ∑ j, Az k 0 (x j))

theorem long_sum (e : Fin 2 → ℂ) (he : ∀ j, (e j).normSq = 1) (k : ℕ) :
    ∑ i, ∑ j, ((conj (e i) * e j)^k).re = 2 + ∑ j, ((conj (e j) * e (j+1))^k).re := by
  have d : ∀ j, (e j^k).re * (e j^k).re + (e j^k).im * (e j^k).im = 1 := fun j => by
    rw [← Complex.normSq_apply, map_pow, he, one_pow]
  simp only [conj_pow_re, Fin.sum_univ_two]
  have d0 := d 0; have d1 := d 1
  simp only [show (0 : Fin 2) + 1 = 1 from rfl, show (1 : Fin 2) + 1 = 0 from rfl]
  linear_combination d0 + d1

theorem long_axis {Y : Config} (hY : minimizes Y) (a : Fin 2 → Label) (inj : Function.Injective a)
    {H s : ℝ} (s0 : 0 < s) (hs2 : s^2 = 1 - H^2) (ha : ∀ j, Y (a j) 2 = H)
    (N : ℕ) (p : ℕ → ℝ) (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹)
    (g : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ) (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ ∀ k, g l k = 0)) (lam : ℝ) :
    29 / 2 * (29 * p 0 - ∑ l ∈ range (N+1), p l) - 1 / 2 * longN N g ρ (fun j => (⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2) +
      (1 + lam * H) / 2 * ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ +
      ∑ z ∈ (univ.map ⟨a, inj⟩)ᶜ, ∑ j, markTerm N g lam H s ⟪Y (a j), Y z⟫ (Y z 2) ‖Y (a j) - Y z‖ ≤ energy Y ∧
      ∀ k, 0 ≤ 2 + ∑ j, Az k 0 ((⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2) := by
  have hy := hY.1.2
  set m : Finset Label := univ.map ⟨a, inj⟩ with hm
  have summ : ∀ f : Label → ℝ, ∑ i ∈ m, f i = ∑ j, f (a j) := fun f => by rw [hm, sum_map]; rfl
  let e : Fin 2 → ℂ := fun j => ((s⁻¹ : ℝ) : ℂ) * az (Y (a j))
  have e1 : ∀ j, (e j).normSq = 1 := fun j => by
    simp only [e]
    rw [Complex.normSq_mul, Complex.normSq_ofReal, az_norm (hy _), ha, ← hs2]; field_simp
  have ey : ∀ j (y : V), ‖y‖ = 1 → ∀ k, ((conj (e j) * az y)^k).re = Az k (y 2) ((⟪Y (a j), y⟫ - H * y 2) / s) := by
    intro j y h k
    refine (Az_re _ ?_ ?_ k).symm
    · have := az_hr (Y (a j)) y
      rw [ha] at this
      simp only [e]
      rw [map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul, this]; field_simp
    · rw [Complex.normSq_mul, Complex.normSq_conj, e1, az_norm h, one_mul]
  have ee : ∀ i j k, ((conj (e i) * e j)^k).re = Az k 0 ((⟪Y (a i), Y (a j)⟫ - H^2) / s^2) := by
    intro i j k
    refine (Az_re _ ?_ ?_ k).symm
    · have := az_hr (Y (a i)) (Y (a j))
      rw [ha, ha] at this
      have h2 : conj (e i) * e j = ((s⁻¹ * s⁻¹ : ℝ) : ℂ) * (conj (az (Y (a i))) * az (Y (a j))) := by
        simp only [e]; rw [map_mul, Complex.conj_ofReal]; push_cast; ring
      rw [h2, Complex.re_ofReal_mul, this]; field_simp
    · rw [Complex.normSq_mul, Complex.normSq_conj, e1, e1]; norm_num
  refine ⟨?_, fun k => ?_⟩
  swap
  · simp only [← ee]
    rw [← long_sum e e1 k]
    simp only [conj_pow_re]
    have : ∑ i, ∑ j, ((e i^k).re * (e j^k).re + (e i^k).im * (e j^k).im) = (∑ i, (e i^k).re)^2 + (∑ i, (e i^k).im)^2 := by
      simp only [sq, sum_mul_sum, sum_add_distrib]
    rw [this]; positivity
  let W : ∀ l, Feat l := fun l => ∑ j, wv l (g l) (e j)
  have nW : ∀ l, ‖W l‖^2 = ∑ k ∈ range (l+1), g l k^2 / wt l k *
      (2 + ∑ j, Az k 0 ((⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2)) := by
    intro l
    rw [← real_inner_self_eq_norm_sq]
    simp only [W, sum_inner, inner_sum, wv_inner]
    rw [show (∑ i, ∑ j, ∑ k ∈ range (l+1), g l k^2 / wt l k * ((conj (e j) * e i)^k).re) =
        ∑ k ∈ range (l+1), ∑ i, ∑ j, g l k^2 / wt l k * ((conj (e j) * e i)^k).re from by
      rw [sum_comm]
      refine (sum_congr rfl fun i _ => sum_comm).trans ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [← mul_sum]
    rw [sum_comm, long_sum e e1 k]
    simp only [ee]
  have cd : mᶜ.card = 29 := by rw [card_compl, hm, card_map]; rfl
  have E := free_energy hy mᶜ N p W (fun l => ρ l * ‖W l‖^2)
    (by
      intro l hl
      rcases (hρ l hl).2 with h | h
      · exact pays_of (hρ l hl).1 h _
      · have z : W l = 0 := by
          simp only [W]
          refine sum_eq_zero fun j _ => ?_
          ext q; simp [wv, h]
        simp only [z]; simpa using pays_zero (n := l) (hρ l hl).1)
    (fun _ _ => 0) (fun i j hij => by simpa using hp i j hij)
  have S := energy_split Y m
  have st := stationary_of_minimizes hY
  have F : ∑ j, ((∑ z ∈ mᶜ, (‖Y (a j) - Y z‖⁻¹)^3 * (Y z 2 - H * ⟪Y (a j), Y z⟫)) +
      H / 2 * ∑ i, ‖Y (a j) - Y (a i)‖⁻¹) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    have f := stationary_projection st (a j) (EuclideanSpace.single 2 (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, ha] at f
    rw [← sum_add_sum_compl m, summ] at f
    simp only [ha] at f
    rw [add_comm, mul_sum]
    rw [sum_congr rfl fun i _ => cube_pair (H := H) (show ‖Y (a j) - Y (a i)‖^2 = 2 - 2*⟪Y (a j), Y (a i)⟫ by
      rw [norm_sub_sq_real, hy, hy]; ring)] at f
    rw [← f]
    congr 1
    exact sum_congr rfl fun z _ => by ring
  have M : ∑ i ∈ m, ∑ j ∈ m, ‖Y i - Y j‖⁻¹ = ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ := by
    simp only [summ, Fin.sum_univ_two, show (0 : Fin 2) + 1 = 1 from rfl,
      show (1 : Fin 2) + 1 = 0 from rfl, sub_self, norm_zero, inv_zero]
    ring
  have M' : ∑ j, ∑ i, ‖Y (a j) - Y (a i)‖⁻¹ = ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ := by
    rw [← M]; simp only [summ]
  have T : ∑ z ∈ mᶜ, ∑ j, markTerm N g lam H s ⟪Y (a j), Y z⟫ (Y z 2) ‖Y (a j) - Y z‖ =
      (∑ z ∈ mᶜ, ∑ i ∈ m, ‖Y i - Y z‖⁻¹) + lam * (∑ j, ∑ z ∈ mᶜ, (‖Y (a j) - Y z‖⁻¹)^3 * (Y z 2 - H * ⟪Y (a j), Y z⟫)) +
      ∑ z ∈ mᶜ, ∑ l ∈ Icc 1 N, ⟪W l, feat l (Y z)⟫ := by
    rw [sum_comm (s := univ) (t := mᶜ), mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [summ, mul_sum, ← sum_add_distrib]
    simp only [W, sum_inner, wv_feat, ey _ _ (hy z)]
    rw [sum_comm (s := Icc 1 N), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [markTerm, Sg]; ring
  rw [sum_add_distrib, ← mul_sum, M'] at F
  rw [T, longN]
  rw [M] at S
  rw [cd] at E
  simp only [nW, sum_const_zero, add_zero] at E
  push_cast at E
  have F' := congrArg (lam * ·) F
  simp only [mul_zero] at F'
  linarith

/-- The bound for an arbitrary direction `n`. -/
theorem long_energy {Y : Config} (hY : minimizes Y) {n : V} (hn : ‖n‖ = 1) (a : Fin 2 → Label)
    (inj : Function.Injective a) {H s : ℝ} (s0 : 0 < s) (hs2 : s^2 = 1 - H^2) (ha : ∀ j, ⟪n, Y (a j)⟫ = H)
    (N : ℕ) (p : ℕ → ℝ) (hp : ∀ i j, i ≠ j → hs N p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹)
    (g : ℕ → ℕ → ℝ) (ρ : ℕ → ℝ) (hρ : ∀ l ∈ Icc 1 N, 0 ≤ p l ∧ (1 ≤ p l * ρ l ∨ ∀ k, g l k = 0)) (lam : ℝ) :
    29 / 2 * (29 * p 0 - ∑ l ∈ range (N+1), p l) - 1 / 2 * longN N g ρ (fun j => (⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2) +
      (1 + lam * H) / 2 * ∑ j, ‖Y (a j) - Y (a (j+1))‖⁻¹ +
      ∑ z ∈ (univ.map ⟨a, inj⟩)ᶜ, ∑ j, markTerm N g lam H s ⟪Y (a j), Y z⟫ ⟪n, Y z⟫ ‖Y (a j) - Y z‖ ≤ energy Y ∧
      ∀ k, 0 ≤ 2 + ∑ j, Az k 0 ((⟪Y (a j), Y (a (j+1))⟫ - H^2) / s^2) := by
  let k : V := EuclideanSpace.single 2 (1 : ℝ)
  have hk : ‖k‖ = 1 := by simp [k]
  let R : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (n - k))ᗮ.reflection
  have Rn : R n = k := Submodule.reflection_sub (hn.trans hk.symm)
  have ax : ∀ y : V, (R y) 2 = ⟪n, y⟫ := fun y => by
    rw [← R.inner_map_map n y, Rn]; simp [k, EuclideanSpace.inner_single_left]
  have ii : ∀ x y : V, ⟪R x, R y⟫ = ⟪x, y⟫ := R.inner_map_map
  have nn : ∀ x y : V, ‖R x - R y‖ = ‖x - y‖ := fun x y => by rw [← map_sub, R.norm_map]
  have en : energy (R ∘ Y) = energy Y := by
    rw [energy_eq_pairs, energy_eq_pairs]; simp only [Function.comp_apply, nn]
  have hZ : minimizes (R ∘ Y) := ⟨⟨R.injective.comp hY.1.1, fun i => by simp [hY.1.2 i]⟩, fun Z hz => by
    rw [en]; exact hY.2 Z hz⟩
  have := long_axis hZ a inj s0 hs2 (fun j => (ax _).trans (ha j)) N p
    (fun i j hij => by simpa only [Function.comp_apply, ii, nn] using hp i j hij) g ρ hρ lam
  simpa only [Function.comp_apply, ii, nn, ax, en] using this

end T31.Two

-- The local theorem audit includes private lemmas.
