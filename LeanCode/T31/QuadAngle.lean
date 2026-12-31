module
public import Mathlib.Analysis.Real.Pi.Bounds
public import T31.QuadCalc
public import T31.QuadBoxSound
public import T31.QuadLocal
public import T31.FaceCos

@[expose] public section
noncomputable section
namespace T31.Quad
open Real Face Finset
set_option maxHeartbeats 1500000

theorem cosine_formula (t : ℤ) : (cosNum t : ℝ) / cs = cosT 12 (rd t) := by
  simp only [cosNum,cs,cosT,sum_range_succ,sum_range_zero,rd,scale]
  push_cast
  norm_num [Nat.factorial]
  ring

theorem dn_pos : (0:ℝ) < dn := by norm_num [dn,scale]
theorem cs_pos : (0:ℝ) < cs := by norm_num [cs]
theorem dd_eq (a : ℤ) : (dd a : ℝ) = dn * dot (rd a) := by
  unfold dd dot rd dn scale
  push_cast
  ring

theorem compare_sound {t r u v : ℤ} (hx : dot (rd u)^2 < 1) (hy : dot (rd v)^2 < 1)
    (test : compareCos t r u v = true) : rd t ≤ α (rd r) (rd u) (rd v) := by
  simp only [compareCos,decide_eq_true_eq] at test
  obtain ⟨ht,ht',h⟩ := test
  have t0 : 0 ≤ rd t := div_nonneg (by exact_mod_cast ht) spos.le
  have tp : rd t ≤ π := by
    refine (rd_le.mpr ht').trans ?_
    have p := Real.pi_gt_d20
    norm_num [rd,scale]
    linarith
  apply angle_lower hx hy t0 tp ((cosine_formula t).le.trans (cos_lower t0))
  generalize hk : dn*dd r-dd u*dd v = K at h
  generalize hl : (dn*dn-dd u*dd u)*(dn*dn-dd v*dd v) = L at h
  have kk : (K:ℝ) = (dn:ℝ)^2 * (dot (rd r) - dot (rd u)*dot (rd v)) := by
    rw [← hk]
    push_cast
    rw [dd_eq,dd_eq,dd_eq]; ring
  have ll : (L:ℝ) = (dn:ℝ)^4 * ((1-dot (rd u)^2)*(1-dot (rd v)^2)) := by
    rw [← hl]; push_cast;rw [dd_eq,dd_eq];ring
  have kn (e : K ≤ 0) : dot (rd r) - dot (rd u)*dot (rd v) ≤ 0 := by
    have e' : (K:ℝ) ≤ 0 := by exact_mod_cast e
    rw [kk] at e'
    exact nonpos_of_mul_nonpos_right e' (pow_pos dn_pos _)
  have dp := dn_pos
  have cp := cs_pos
  rcases h with ⟨a,b|b⟩|⟨a,b⟩
  · exact .inl ⟨div_nonneg (by exact_mod_cast a) cp.le,.inl (kn b)⟩
  · refine .inl ⟨div_nonneg (by exact_mod_cast a) cp.le,.inr ?_⟩
    have e : (K:ℝ)*K*(cs*cs:ℝ) ≤ (cosNum t:ℝ)*cosNum t*L := by exact_mod_cast b
    rw [kk,ll] at e
    field_simp
    apply (mul_le_mul_iff_right₀ (pow_pos dp 4)).mp
    linarith only [e]
  · refine .inr ⟨kn a,?_⟩
    have e : (cosNum t:ℝ)*cosNum t*L ≤ (K:ℝ)*K*(cs*cs:ℝ) := by exact_mod_cast b
    rw [kk,ll] at e
    field_simp
    apply (mul_le_mul_iff_right₀ (pow_pos dp 4)).mp
    linarith only [e]
end T31.Quad

-- The local theorem audit includes private lemmas.
