module
public import T31.FanPlane
public import T31.TwoCap
public import T31.TriStar

@[expose] public section
namespace T31.Fan
open Two Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def slopeR (r : ℝ) := r / √(4-r^2)
def slopeH (s : ℝ) := s / √(1-s^2)

structure TriData where
  m : ℕ → ℝ
  ρ : ℕ → ℝ
  e : ℕ → ℝ
  f : ℕ → ℝ
  g : ℕ → ℝ
  z : ℝ
  c : ℝ
  w0 : ℝ
  w1 : ℝ

namespace TriData
variable (D : TriData)
def u (d : ℕ) (s : ℝ) : ℝ := s * D.f d - D.g d
def lin (t : ℝ) : ℝ := ∑ d ∈ Icc 1 17, D.e d * Zonal.P d t
/-- Contribution of one plane of height `s` with `m = ⟪l, n⟫`. -/
def one (s m : ℝ) : ℝ :=
  -30 * D.u 0 s - ∑ d ∈ Icc 1 17, D.ρ d * (D.u d s * (D.e d * Zonal.P d m + D.u d s / 2))
/-- Contribution of two planes with `t = ⟪n, n'⟫`. -/
def two (s s' t : ℝ) : ℝ := -∑ d ∈ Icc 1 17, D.ρ d * (D.u d s * D.u d s' * Zonal.P d t)
def w (s : ℝ) : ℝ := D.w0 + s * D.w1
def base : ℝ := (900 * D.m 0 - 30 * ∑ d ∈ range 18, D.m d) / 2 - (∑ d ∈ Icc 1 17, D.ρ d * D.e d ^ 2) / 2 + 27 * D.z - U

structure Cert : Prop where
  pay : ∀ d ∈ Icc 1 17, 0 ≤ D.m d ∧ (1 ≤ D.m d * D.ρ d ∨ (D.e d = 0 ∧ D.f d = 0 ∧ D.g d = 0))
  c0 : 0 ≤ D.c
  res : ∀ r : ℝ, 0.519 ≤ r → r ≤ 2 → Two.hs 17 D.m (1 - r ^ 2 / 2) ≤ r⁻¹
  rest : ∀ r : ℝ, 0.853 ≤ r → r ≤ 2 → D.z ≤ r⁻¹ + D.lin (1 - r ^ 2 / 2)
  cap : ∀ s t : ℝ, 0.845 ≤ s → s ≤ 0.925 → -1 ≤ t → t ≤ s → -D.u 0 s ≤ ∑ d ∈ Icc 1 17, D.u d s * Zonal.P d t
  cross : ∀ s s' t : ℝ, 0.845 ≤ s → s ≤ 0.925 → 0.845 ≤ s' → s' ≤ 0.925 → 0.39 ≤ t → t ≤ 0.94 →
    (D.w s + D.w s') / 2 ≤ D.two s s' t
  inc : ∀ s r : ℝ, 0.845 ≤ s → s ≤ 0.925 → 0.519 ≤ r → r ≤ 1.063 →
    0 < D.base / 3 + r⁻¹ + D.lin (1 - r ^ 2 / 2) + D.one s s + D.w s + D.c * (2 * (slopeR r * slopeH s) - 1)
end TriData

set_option maxHeartbeats 2400000
theorem energy_bound {D : TriData} (C : D.Cert) {Y : Config} (hy : admissible Y)
    (sep : ∀ i j, i ≠ j → 0.519 < chord Y i j) {l i j k : Label}
    (far : ∀ a, l ≠ a → a ≠ i → a ≠ j → a ≠ k → 0.853 ≤ chord Y l a)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) {n1 n2 n3 : V} {s1 s2 s3 : ℝ}
    (u1 : ‖n1‖ = 1) (u2 : ‖n2‖ = 1) (u3 : ‖n3‖ = 1) (a1 : 0.845 ≤ s1) (b1 : s1 ≤ 0.925) (a2 : 0.845 ≤ s2) (b2 : s2 ≤ 0.925)
    (a3 : 0.845 ≤ s3) (b3 : s3 ≤ 0.925) (m1 : ∀ m, ⟪n1, Y m⟫ ≤ s1) (m2 : ∀ m, ⟪n2, Y m⟫ ≤ s2) (m3 : ∀ m, ⟪n3, Y m⟫ ≤ s3) :
    U + D.base + (‖Y l - Y i‖⁻¹ + D.lin ⟪Y l, Y i⟫) + (‖Y l - Y j‖⁻¹ + D.lin ⟪Y l, Y j⟫) +
      (‖Y l - Y k‖⁻¹ + D.lin ⟪Y l, Y k⟫) + D.one s1 ⟪Y l, n1⟫ + D.one s2 ⟪Y l, n2⟫ + D.one s3 ⟪Y l, n3⟫ +
      D.two s1 s2 ⟪n1, n2⟫ + D.two s2 s3 ⟪n2, n3⟫ + D.two s3 s1 ⟪n3, n1⟫ ≤ energy Y := by
  classical
  have un := hy.2
  have two (i j : Label) : ‖Y i - Y j‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [un, un]; norm_num)
  let W : ∀ d, Two.Feat d := fun d => D.e d • Two.feat d (Y l) + D.u d s1 • Two.feat d n1 + D.u d s2 • Two.feat d n2 +
    D.u d s3 • Two.feat d n3
  have E := Two.free_energy un ({l}ᶜ : Finset Label) 17 D.m W (fun d => D.ρ d * ‖W d‖ ^ 2) (fun d hd => by
      obtain ⟨p0, p1 | ⟨z1, z2, z3⟩⟩ := C.pay d hd
      · exact Two.pays_of p0 p1 _
      · have : W d = 0 := by simp [W, TriData.u, z1, z2, z3]
        simp only [this, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact Two.pays_zero p0) (fun _ _ => 0) (fun a b ab => by
      have := C.res ‖Y a - Y b‖ (sep a b ab).le (two a b)
      rw [← inner_eq_chord un] at this
      rw [add_zero]; exact this)
  have card : (({l}ᶜ : Finset Label).card : ℝ) = 30 := by
    rw [card_compl, card_singleton, Fintype.card_fin]; norm_num
  rw [card] at E
  have split := Two.energy_split Y {l}
  simp only [sum_singleton, sub_self, norm_zero, inv_zero, add_zero] at split
  have norm (d : ℕ) : D.ρ d * ‖W d‖ ^ 2 = D.ρ d * D.e d ^ 2 +
      2 * (D.ρ d * (D.u d s1 * (D.e d * Zonal.P d ⟪Y l, n1⟫ + D.u d s1 / 2))) +
      2 * (D.ρ d * (D.u d s2 * (D.e d * Zonal.P d ⟪Y l, n2⟫ + D.u d s2 / 2))) +
      2 * (D.ρ d * (D.u d s3 * (D.e d * Zonal.P d ⟪Y l, n3⟫ + D.u d s3 / 2))) +
      2 * (D.ρ d * (D.u d s1 * D.u d s2 * Zonal.P d ⟪n1, n2⟫)) +
      2 * (D.ρ d * (D.u d s2 * D.u d s3 * Zonal.P d ⟪n2, n3⟫)) +
      2 * (D.ρ d * (D.u d s3 * D.u d s1 * Zonal.P d ⟪n3, n1⟫)) := by
    have e1 : ⟪n3, n1⟫ = ⟪n1, n3⟫ := real_inner_comm _ _
    have o {v : V} (hv : ‖v‖ = 1) : ⟪Two.feat d v, Two.feat d v⟫ = 1 := by
      rw [Two.inner_feat d hv hv, real_inner_self_eq_norm_sq, hv, one_pow, Zonal.P_one]
    have q {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ⟪Two.feat d v, Two.feat d w⟫ = Zonal.P d ⟪v, w⟫ := Two.inner_feat d hv hw
    rw [← real_inner_self_eq_norm_sq, e1]
    simp only [W, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, o (un l), o u1, o u2, o u3,
      real_inner_comm (Two.feat d (Y l)) (Two.feat d n1), real_inner_comm (Two.feat d (Y l)) (Two.feat d n2),
      real_inner_comm (Two.feat d (Y l)) (Two.feat d n3), real_inner_comm (Two.feat d n1) (Two.feat d n2),
      real_inner_comm (Two.feat d n2) (Two.feat d n3), real_inner_comm (Two.feat d n1) (Two.feat d n3)]
    rw [q (un l) u1, q (un l) u2, q (un l) u3, q u1 u2, q u2 u3, q u1 u3]
    ring
  have norms : ∑ d ∈ Icc 1 17, D.ρ d * ‖W d‖ ^ 2 = ∑ d ∈ Icc 1 17, D.ρ d * D.e d ^ 2 -
      2 * (D.one s1 ⟪Y l, n1⟫ + 30 * D.u 0 s1) - 2 * (D.one s2 ⟪Y l, n2⟫ + 30 * D.u 0 s2) -
      2 * (D.one s3 ⟪Y l, n3⟫ + 30 * D.u 0 s3) - 2 * D.two s1 s2 ⟪n1, n2⟫ - 2 * D.two s2 s3 ⟪n2, n3⟫ -
      2 * D.two s3 s1 ⟪n3, n1⟫ := by
    rw [sum_congr rfl fun d _ => norm d]
    simp only [sum_add_distrib, ← mul_sum, TriData.one, TriData.two]
    ring
  have inner (m : Label) : D.lin ⟪Y l, Y m⟫ - D.u 0 s1 - D.u 0 s2 - D.u 0 s3 ≤ ∑ d ∈ Icc 1 17, ⟪W d, Two.feat d (Y m)⟫ := by
    have g {n : V} (hn : ‖n‖ = 1) : -1 ≤ ⟪n, Y m⟫ := by
      have := (abs_le.mp (abs_real_inner_le_norm n (Y m))).1
      rw [hn, un] at this; linarith
    have h1 := C.cap s1 _ a1 b1 (g u1) (m1 m)
    have h2 := C.cap s2 _ a2 b2 (g u2) (m2 m)
    have h3 := C.cap s3 _ a3 b3 (g u3) (m3 m)
    have e : ∑ d ∈ Icc 1 17, ⟪W d, Two.feat d (Y m)⟫ = D.lin ⟪Y l, Y m⟫ + ∑ d ∈ Icc 1 17, D.u d s1 * Zonal.P d ⟪n1, Y m⟫ +
        ∑ d ∈ Icc 1 17, D.u d s2 * Zonal.P d ⟪n2, Y m⟫ + ∑ d ∈ Icc 1 17, D.u d s3 * Zonal.P d ⟪n3, Y m⟫ := by
      rw [TriData.lin, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      simp only [W, inner_add_left, real_inner_smul_left]
      rw [Two.inner_feat d (un l) (un m), Two.inner_feat d u1 (un m), Two.inner_feat d u2 (un m), Two.inner_feat d u3 (un m)]
    rw [e]; linarith
  have inners := sum_le_sum fun m (_ : m ∈ ({l}ᶜ : Finset Label)) => inner m
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at inners
  rw [card] at inners
  -- the 27 other points
  have rest : 27 * D.z + ((‖Y l - Y i‖⁻¹ + D.lin ⟪Y l, Y i⟫) + (‖Y l - Y j‖⁻¹ + D.lin ⟪Y l, Y j⟫) +
      (‖Y l - Y k‖⁻¹ + D.lin ⟪Y l, Y k⟫)) ≤ ∑ m ∈ ({l}ᶜ : Finset Label), (‖Y l - Y m‖⁻¹ + D.lin ⟪Y l, Y m⟫) := by
    have sub : ({i, j, k} : Finset Label) ⊆ {l}ᶜ := by
      intro a; simp only [mem_insert, mem_singleton, mem_compl]
      rintro (rfl | rfl | rfl) <;> [exact li.symm; exact lj.symm; exact lk.symm]
    rw [← sum_sdiff sub, sum_insert (by simp [ij, ki.symm]), sum_insert (by simp [jk]), sum_singleton, ← add_assoc]
    have cd : (((({l}ᶜ : Finset Label) \ {i, j, k}).card : ℕ) : ℝ) = 27 := by
      rw [card_sdiff_of_subset sub, card_compl, card_singleton, Fintype.card_fin, card_insert_of_notMem (by simp [ij, ki.symm]),
        card_insert_of_notMem (by simp [jk]), card_singleton]; norm_num
    have low := sum_le_sum fun m (hm : m ∈ ({l}ᶜ : Finset Label) \ {i, j, k}) => by
      have lm : l ≠ m := by
        have := (mem_sdiff.mp hm).1; simp only [mem_compl, mem_singleton] at this; exact fun e => this e.symm
      have h := (mem_sdiff.mp hm).2
      simp only [mem_insert, mem_singleton, not_or] at h
      have := C.rest ‖Y l - Y m‖ (far m lm h.1 h.2.1 h.2.2) (two l m)
      rw [← inner_eq_chord un] at this
      exact this
    rw [sum_const, nsmul_eq_mul, cd] at low
    linarith
  rw [sum_add_distrib] at rest
  simp only [sum_const_zero, add_zero] at E
  rw [TriData.base]
  linarith

end
end T31.Fan

-- The local theorem audit includes private lemmas.
