module
public import T31.TwoSupport
public import T31.TwoExpose

@[expose] public section

/-! A least supporting plane has a triple for which the three azimuth
cosines sum to at most −1. Pick a pair of largest angular separation,
then a vertex on the opposite side of their angular bisector. -/
noncomputable section
namespace T31.Two
open Finset
open scoped RealInnerProductSpace Topology

theorem least_rich {Y : Config} {h h' : ℝ} (h0 : 0 ≤ h') (lo : Cap Y h') (no : ¬ Cap Y h) :
    ∃ (n : V) (H : ℝ), ‖n‖ = 1 ∧ h' < H ∧ H ≤ h ∧ (∀ l, ⟪n, Y l⟫ ≤ H) ∧
      ∃ S : Finset Label, 3 ≤ S.card ∧ (∀ i ∈ S, ⟪n,Y i⟫ = H) ∧
        ∀ v, Ortho n v → ∃ i ∈ S, 0 < ⟪v,Y i⟫ := by
  classical
  let f : V → ℝ := fun n => univ.sup' ⟨0, mem_univ _⟩ fun i => ⟪n, Y i⟫
  have fc : Continuous f := Continuous.finset_sup'_apply _ fun i _ => continuous_id.inner continuous_const
  have le : ∀ n i, ⟪n, Y i⟫ ≤ f n := fun n i => le_sup' (fun i => ⟪n, Y i⟫) (mem_univ i)
  have lt : ∀ n x, (∀ i, ⟪n, Y i⟫ < x) → f n < x := fun n x hx => (sup'_lt_iff _).mpr fun i _ => hx i
  simp only [Cap, not_forall, not_exists, not_lt] at no
  obtain ⟨n0, hn0, up⟩ := no
  obtain ⟨n, hn, mn⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn ⟨n0, by simpa using hn0⟩ fc.continuousOn
  have n1 : ‖n‖ = 1 := by simpa using hn
  have Hh : f n ≤ h := (mn (show n0 ∈ Metric.sphere (0 : V) 1 by simpa using hn0)).trans (sup'_le _ _ fun i _ => up i)
  obtain ⟨i0, hi0⟩ := lo n n1
  have H0 : 0 < f n := h0.trans_lt (hi0.trans_le (le n i0))
  refine ⟨n, f n, n1, hi0.trans_le (le n i0), Hh, le n, ?_⟩
  let S : Finset Label := univ.filter fun i => ⟪n, Y i⟫ = f n
  have rich : ∀ v, Ortho n v → ∃ i ∈ S, 0 < ⟪v,Y i⟫ := by
    intro v ov
    by_contra! h
    have ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ⟪n, Y i⟫ < f n → ⟪cur n v t, Y i⟫ < f n := by
      refine Filter.eventually_all.mpr fun i => ?_
      by_cases q : ⟪n, Y i⟫ < f n
      · have ct : Continuous fun t => ⟪cur n v t, Y i⟫ := (cur_contDiff 0 n v).continuous.inner continuous_const
        have e0 : ⟪cur n v 0, Y i⟫ = ⟪n, Y i⟫ := by simp [cur]
        exact (ct.continuousAt.eventually_lt continuousAt_const (by rw [e0]; exact q)).mono fun _ h _ => h
      · exact Filter.Eventually.of_forall fun _ h => absurd h q
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp ev
    let t := min (ε / 2) 1
    have t0 : 0 < t := lt_min (half_pos ε0) one_pos
    have t1 : t ≤ 1 := min_le_right _ _
    have tε : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos t0]; exact (min_le_left _ _).trans_lt (half_lt_self ε0)
    have pi := Real.pi_gt_three
    have cs : Real.cos t < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) t0; rwa [Real.cos_zero] at this
    have sn : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
    have small : f (cur n v t) < f n := by
      refine lt _ _ fun i => ?_
      rcases (le n i).lt_or_eq with q | q
      · exact hε tε i q
      · have w : ⟪v,Y i⟫ ≤ 0 := h i (mem_filter.mpr ⟨mem_univ _,q⟩)
        rw [inner_cur, q]
        nlinarith [mul_nonneg sn.le (neg_nonneg.mpr w), mul_pos H0 (sub_pos.mpr cs)]
    exact absurd (mn (show cur n v t ∈ Metric.sphere (0 : V) 1 by simpa using ov.cur t)) (not_le.mpr small)
  
  refine ⟨S, ?_, fun _ hi => (mem_filter.mp hi).2, rich⟩
  by_contra! c
  obtain ⟨b, d, hS⟩ : ∃ b d, S ⊆ {b, d} := by
    have c2 : S.card ≤ 2 := by omega
    interval_cases k : S.card
    · exact ⟨0, 0, by rw [card_eq_zero.mp k]; simp⟩
    · obtain ⟨b, hb⟩ := card_eq_one.mp k; exact ⟨b, b, by simp [hb]⟩
    · obtain ⟨b, d, -, hb⟩ := card_eq_two.mp k; exact ⟨b, d, hb.subset⟩
  obtain ⟨v, ov, sv, sd⟩ : ∃ v, Ortho n v ∧ ⟪v, Y b⟫ ≤ 0 ∧ ⟪v, Y d⟫ ≤ 0 := by
    obtain ⟨v, ov, z⟩ := exists_ortho n1 (Y b - Y d)
    rw [inner_sub_right, sub_eq_zero] at z
    rcases le_total ⟪v, Y b⟫ 0 with g | g
    · exact ⟨v, ov, g, z ▸ g⟩
    · exact ⟨-v, ⟨n1, by rw [norm_neg, ov.he], by rw [inner_neg_right, ov.hxe, neg_zero]⟩, by simpa using g, by simpa [← z] using g⟩
  obtain ⟨i,hi,lt⟩ := rich v ov
  rcases mem_insert.mp (hS hi) with rfl | r
  · exact lt.not_ge sv
  · rw [mem_singleton.mp r] at lt
    exact lt.not_ge sd

private theorem bisector_bound {x y z : ℝ} (h : 1 - x^2 = y^2 + z^2 - 2*x*y*z)
    (xn : x < 0) (xy : x ≤ y) (xz : x ≤ z) (u : y+z ≤ 0) : 1+x+y+z ≤ 0 := by
  by_contra! b
  have pos : 0 < 1+x := by linarith
  have a := mul_pos (show 0 < 1+x+(y+z) by linarith) (show 0 < 1+x-(y+z) by linarith)
  have c := mul_nonneg (mul_nonneg (show 0 ≤ 2*(1+x) by linarith)
    (sub_nonneg.mpr xy)) (sub_nonneg.mpr xz)
  have d := mul_pos (show 0 < -2*x by linarith) (mul_pos pos (show 0 < 1+x-(y+z) by linarith))
  linarith only [a,c,d,h]

set_option maxHeartbeats 1500000 in
theorem spread_triple {n : V} {S : Finset Label} (sz : 3 ≤ S.card) (e : Label → V)
    (oe : ∀ i ∈ S, Ortho n (e i))
    (rich : ∀ v : V, ⟪n,v⟫ = 0 → v ≠ 0 → ∃ i ∈ S, ⟪v,e i⟫ < 0) :
    ∃ a : Fin 3 → Label, Function.Injective a ∧ (∀ j, a j ∈ S) ∧
      1 + ⟪e (a 0), e (a 1)⟫ + ⟪e (a 1), e (a 2)⟫ + ⟪e (a 2), e (a 0)⟫ ≤ 0 := by
  classical
  have sn : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨⟨i,j⟩,ij,mn⟩ := exists_min_image (S ×ˢ S) (fun p => ⟪e p.1,e p.2⟫) (sn.product sn)
  obtain ⟨hi,hj⟩ := mem_product.mp ij
  have lo : ∀ a ∈ S, ∀ b ∈ S, ⟪e i,e j⟫ ≤ ⟪e a,e b⟫ :=
    fun a ha b hb => mn (a,b) (mem_product.mpr ⟨ha,hb⟩)
  have ii := oe i hi
  have jj := oe j hj
  obtain ⟨l,hl,lt⟩ := rich (e i) ii.hxe (norm_ne_zero_iff.mp (by rw [ii.he];norm_num))
  have neg := lt_of_le_of_lt (lo i hi l hl) lt
  have ne : i ≠ j := by
    rintro rfl
    rw [real_inner_self_eq_norm_sq,ii.he] at neg
    norm_num at neg
  have low := (abs_le.mp (abs_real_inner_le_norm (e i) (e j))).1
  rw [ii.he,jj.he,mul_one] at low
  obtain ⟨k,hk,ik,jk,w⟩ : ∃ k ∈ S, i ≠ k ∧ j ≠ k ∧ ⟪e i + e j,e k⟫ ≤ 0 := by
    by_cases zero : e i + e j = 0
    · have hsub : ¬ S ⊆ {i,j} := by
        intro bad
        have h := card_le_card bad
        rw [card_pair ne] at h; omega
      obtain ⟨k,hk,kij⟩ := not_subset.mp hsub
      simp only [mem_insert,mem_singleton,not_or] at kij
      exact ⟨k,hk,Ne.symm kij.1,Ne.symm kij.2,by rw [zero,inner_zero_left]⟩
    obtain ⟨k,hk,b⟩ := rich _ (by rw [inner_add_right,ii.hxe,jj.hxe,zero_add]) zero
    refine ⟨k,hk,?_,?_,b.le⟩
    · rintro rfl
      rw [inner_add_left,real_inner_self_eq_norm_sq,ii.he,real_inner_comm] at b; linarith
    · rintro rfl
      rw [inner_add_left,real_inner_self_eq_norm_sq,jj.he] at b; linarith
  have kk := oe k hk
  have h := normal_part ii.he jj.he ii.hx kk.he ii.hxe jj.hxe
  rw [kk.hxe] at h
  norm_num at h
  rw [inner_add_left] at w
  have c := bisector_bound h neg (lo _ hi _ hk) (lo _ hj _ hk) w
  refine ⟨![i,j,k], ?_, ?_, ?_⟩
  · intro l m
    fin_cases l <;> fin_cases m <;> simp [ne,ik,jk,ne.symm,ik.symm,jk.symm]
  · intro l; fin_cases l <;> assumption
  · change 1 + ⟪e i,e j⟫ + ⟪e j,e k⟫ + ⟪e k,e i⟫ ≤ 0
    rw [real_inner_comm (e i) (e k)]
    linarith
end T31.Two

-- The local theorem audit includes private lemmas.
