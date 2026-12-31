module
public import T31.TwoTriSound

@[expose] public section
noncomputable section
namespace T31.Two
open Finset Zonal
variable {D : TriDat}
set_option maxHeartbeats 2400000
theorem rowChain_sound : ∀ (l : List TriRow) (a : ℤ), rowChain a l = true → ∀ s : ℝ, (a : ℝ) / 1000 ≤ s → s ≤ 0.925 →
    ((a : ℝ) / 1000 < s ∨ l ≠ []) → ∃ o ∈ l, (o.w : ℝ) / 1000 ≤ s ∧ s ≤ o.v / 1000
  | [], a, h, s, h0, h1, h2 => by
    simp only [rowChain, beq_iff_eq] at h
    rcases h2 with h2 | h2
    · rw [h] at h2; push_cast at h2; linarith
    · exact absurd rfl h2
  | o :: l, a, h, s, h0, h1, h2 => by
    simp only [rowChain, Bool.and_eq_true, beq_iff_eq] at h
    rcases le_or_gt s (o.v / 1000) with c | c
    · exact ⟨o, List.mem_cons_self, by rw [← h.1]; exact h0, c⟩
    · obtain ⟨p, hp, q⟩ := rowChain_sound l o.v h.2 s c.le h1 (.inl c)
      exact ⟨p, List.mem_cons_of_mem _ hp, q⟩

theorem triCert_of (h : triCheck D = true) : (triR D).Cert := by
  simp only [triCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hX, ⟨S0, T0, R0, c0⟩, ⟨lm, le, lf, lg, lr⟩, pay, ⟨hr, hr'⟩, ⟨hz, hz'⟩, ⟨hq, hq'⟩, hi, ⟨x0, x1, x2⟩, hb, hc, ha⟩ := h
  have S0' : (0 : ℝ) < D.S := by exact_mod_cast S0
  have T0' : (0 : ℝ) < D.T := by exact_mod_cast T0
  have R0' : (0 : ℝ) < D.R := by exact_mod_cast R0
  have c0' : (0 : ℝ) ≤ D.c := by exact_mod_cast c0
  rw [List.all_eq_true] at pay ha
  have rho0 : ∀ l ∈ Icc 1 17, 0 ≤ (triR D).ρ l := fun l hl => by
    have p := pay l (List.mem_range.mpr (by have := (mem_Icc.mp hl).2; omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at p
    exact div_nonneg (by exact_mod_cast p.1) R0'.le
  have base : (D.b : ℝ) / D.S ≤ (triR D).base / 3 := by
    have hb' : (6 * D.b * (D.R * D.S * 1000000) + 2 * 385530839 * (D.R * (D.S * D.S)) : ℝ) ≤
      1000000 * ((900 * D.m.getD 0 0 - 30 * sumI D.m + 54 * D.z) * (D.R * D.S) -
        sumI (tab 18 fun l => if l = 0 then 0 else D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0))) := by exact_mod_cast hb
    have s3 : ∑ l ∈ Icc 1 17, ((if l = 0 then 0 else D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0) : ℤ) : ℝ) =
        ∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0) : ℝ) := by
      refine sum_congr rfl fun l hl => ?_
      rw [if_neg (by have := (mem_Icc.mp hl).1; omega)]; push_cast; ring
    rw [sumI_tab, s3, if_pos rfl, sumI_18 lm] at hb'
    have e1 : ∑ l ∈ range 18, coefs D.S D.m l = (∑ l ∈ range 18, (D.m.getD l 0 : ℝ)) / D.S := by
      rw [sum_div]; rfl
    have e2 : ∑ l ∈ Icc 1 17, (triR D).ρ l * (triR D).e l ^ 2 =
        (∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0) : ℝ)) / (D.R * D.S^2) := by
      rw [sum_div]; refine sum_congr rfl fun l _ => ?_
      simp only [triR]; field_simp
    rw [Fan.TriData.base, e2, show (triR D).m = coefs D.S D.m from rfl, e1, show (triR D).z = D.z / D.S from rfl, coefs, U]
    generalize ∑ l ∈ range 18, (D.m.getD l 0 : ℝ) = A at hb' ⊢
    generalize ∑ l ∈ Icc 1 17, (D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0) : ℝ) = B at hb' ⊢
    push_cast at hb'
    have e3 : ((900 * ((D.m.getD 0 0 : ℝ) / D.S) - 30 * (A / D.S)) / 2 - B / (D.R * D.S^2) / 2 + 27 * (D.z / D.S) - 385.530839) / 3 =
        (1000000 * ((900 * D.m.getD 0 0 - 30 * A + 54 * D.z) * (D.R * D.S) - B) - 2 * 385530839 * (D.R * (D.S * D.S))) /
          (6 * (D.R * D.S * 1000000) * D.S) := by field_simp; ring
    rw [e3, div_le_div_iff₀ S0' (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hb' S0'.le]
  refine ⟨fun l hl => ?_, div_nonneg c0' S0'.le, fun r r0 r2 => ?_, fun r r0 r2 => ?_, fun s t s0 s1 t0 ts => ?_,
    fun s s' t s0 s1 s0' s1' t0 t1 => ?_, fun s r s0 s1 r0 r1 => ?_⟩
  · have hl' := mem_Icc.mp hl
    have p := pay l (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at p
    obtain ⟨-, p | ⟨p, q⟩⟩ := p
    · omega
    · refine ⟨div_nonneg (by exact_mod_cast p) S0'.le, q.imp (fun q => ?_) fun ⟨a, b, c⟩ => ?_⟩
      · change 1 ≤ (D.m.getD l 0 : ℝ) / D.S * ((D.rho.getD l 0 : ℝ) / D.R)
        rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast q
      · simp only [triR, a, b, c]; simp
  · have := resid_sound hX S0 (h := D.m) (by omega) (by norm_num) hr (by linarith : 0 < r) (by push_cast; linarith)
      (by rw [hr']; push_cast; linarith)
    rw [show (triR D).m = coefs D.S D.m from rfl, hs_serD _ _ 17 lm]; exact this.le
  · have := resid_sound hX S0 (h := restL D (-D.z)) (by rw [restL, tab_length]; norm_num) (by norm_num) hz (by linarith : 0 < r)
      (by push_cast; linarith) (by rw [hz']; push_cast; linarith)
    rw [rest_at S0', div_lt_iff₀ S0'] at this
    change (D.z : ℝ) / D.S ≤ _
    rw [div_le_iff₀ S0']; push_cast at this; linarith
  · have q := (Rel.lin D.X D.f leg).posOn hX (by norm_num) hq (x := t) (by push_cast; linarith) (by rw [hq']; push_cast; linarith)
    rw [lin_leg _ (by omega)] at q
    have q := pos_of_mul_pos_right q (by norm_num)
    have z := ev_zero hi t
    rw [ev_sub, ev_mul, ev_lin _ (by omega), ev_lin _ (by omega), ser_eq, ser_eq] at z
    simp only [ev_cons, ev_nil] at z
    push_cast at z
    have z' : serD 0 D.g t = t * serD 0 D.f t := by linarith
    have e : (triR D).u 0 s + ∑ l ∈ Icc 1 17, (triR D).u l s * P l t = (s * serD 0 D.f t - serD 0 D.g t) / D.T := by
      rw [serD_18 lf, serD_18 lg, mul_add, mul_sum, add_sub_add_comm, ← sum_sub_distrib, add_div, sum_div]
      refine congrArg₂ _ ?_ (sum_congr rfl fun l _ => ?_)
      · simp only [Fan.TriData.u, triR]; field_simp
      · simp only [Fan.TriData.u, triR]; field_simp
    rw [z', ← sub_mul] at e
    have : 0 ≤ (s - t) * serD 0 D.f t / D.T := div_nonneg (mul_nonneg (sub_nonneg.mpr ts) q.le) T0'.le
    linarith
  · have a := twoOk_sound hX S0' T0' R0' x0 (t := t) (by push_cast; linarith) (by push_cast; linarith)
    have b := twoOk_sound hX S0' T0' R0' x1 (t := t) (by push_cast; linarith) (by push_cast; linarith)
    have d := twoOk_sound hX S0' T0' R0' x2 (t := t) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at a b d
    exact cross_box (p := 845 / 1000) (q := 925 / 1000) (by norm_num)
      (by linarith) (by linarith) (by linarith) (by linarith) a.le b.le d.le
  · obtain ⟨o, ho, h0, h1⟩ := rowChain_sound _ _ hc s (by push_cast; linarith) s1 (.inr fun e => by
      rw [e] at hc; exact absurd hc (by decide))
    have row := ha o ho
    simp only [triRowOk, Bool.and_eq_true, decide_eq_true_eq] at row
    obtain ⟨⟨w0,wv,t0,ts⟩,p,q,j⟩ := row
    have low := oneOk_sound hX S0' T0' R0' p h0 h1
    have high := oneOk_sound hX S0' T0' R0' q h0 h1
    have gap : (0:ℝ) < o.v/1000 - o.w/1000 := by
      have : (o.w:ℝ) < o.v := by exact_mod_cast wv
      linarith
    let θ : ℝ := (s-o.w/1000)/(o.v/1000-o.w/1000)
    have u : 0 ≤ θ := div_nonneg (by linarith) gap.le
    have v : θ ≤ 1 := (div_le_one gap).mpr (by linarith)
    have eq : s = (1-θ) * (o.w/1000) + θ * (o.v/1000) := by
      have g : θ * (o.v/1000 - o.w/1000) = s-o.w/1000 := div_mul_cancel₀ _ gap.ne'
      linarith only [g]
    have planes : (o.μ:ℝ)/D.S ≤ (triR D).one s s + (triR D).w s := by
      refine le_trans ?_ (one_concave rho0 u v eq)
      linarith only [mul_le_mul_of_nonneg_left low.le (sub_nonneg.mpr v),mul_le_mul_of_nonneg_left high.le u]
    have chord := nearOk_sound hX S0' j r0 (by push_cast; linarith) (by linarith)
    have ht : (o.t : ℝ) / 10000 ≤ Fan.slopeH s := by
      apply Fan.slope_lower (x := o.w/1000) (by nlinarith) (by positivity) h0 (by positivity)
      have th : (o.t:ℝ)^2 * (1000000-(o.w:ℝ)^2) ≤ 100000000*(o.w:ℝ)^2 := by exact_mod_cast ts
      linarith
    have prod := mul_le_mul_of_nonneg_left ht (by linarith [Fan.slopeR_low r0 r1] : 0 ≤ Fan.slopeR r)
    have bound := mul_le_mul_of_nonneg_left prod (div_nonneg c0' S0'.le)
    change 0 < (triR D).base / 3 + r⁻¹ + (triR D).lin (1 - r^2/2) + (triR D).one s s + (triR D).w s +
      D.c / D.S * (2 * (Fan.slopeR r * Fan.slopeH s) - 1)
    change 0 < (D.b:ℝ)/D.S + r⁻¹ + (triR D).lin (1 - r^2/2) + o.μ/D.S +
      D.c / D.S * (2 * (Fan.slopeR r * (o.t/10000)) - 1) at chord
    linarith only [base,planes,chord,bound]
end T31.Two

-- The local theorem audit includes private lemmas.
