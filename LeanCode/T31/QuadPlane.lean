module
public import T31.QuadMv

@[expose] public section
noncomputable section
namespace T31.Quad
open Real
set_option maxHeartbeats 600000
variable {a b c h s : Box} {x y z p : ℝ}

theorem one : Has 1 1 := by simpa using has_num 1
theorem two : Has 2 2 := by simpa using has_num 2
theorem four : Has 4 4 := by simpa using has_num 4
theorem half_has : Has half (1/2) := by
  convert! has_pt 500000000000 using 1
  norm_num [rd,scale]
theorem quarter_has : Has quarter (1/4) := by
  convert! has_pt 250000000000 using 1
  norm_num [rd,scale]

theorem xdot_sound (hx : Has a x) : Has (xdot a) (dot x) := by
  simpa only [xdot,dot,pow_two,div_eq_mul_inv,one_mul] using one.sub ((hx.mul hx).mul half_has)
theorem xcap_sound (hp : Has h p) (hx : Has a x) (hy : Has b y) (hz : Has c z) :
    Has (xcap h a b c) (cap p x y z) := by
  have t := ((hx.mul hx).add (hy.mul hy)).sub (hz.mul hz)
  simpa only [xcap,cap,pow_two] using (((four.mul (hx.mul hx)).mul (hy.mul hy)).sub (t.mul t)).sub
    (((hp.mul (hx.mul hx)).mul (hy.mul hy)).mul (hz.mul hz))
theorem xdc_sound (hp : Has h p) (hx : Has a x) (hy : Has b y) (hz : Has c z) :
    Has (xdc h a b c) (dc p x y z) := by
  simpa only [xdc,dc,pow_two] using (two.mul hx).mul
    ((two.mul (((hy.mul hy).add (hz.mul hz)).sub (hx.mul hx))).sub ((hp.mul (hy.mul hy)).mul (hz.mul hz)))

theorem cap_rot (p x y z : ℝ) : cap p y z x = cap p x y z := by unfold cap; ring
theorem plane_sound (hp : Has h p) (hx : Has a x) (hy : Has b y) (hz : Has c z) :
    Has (plane h a b c) (cap p x y z) := by
  have r := three_var (F:=cap p) (G:=dc p) (H:=fun x y z => dc p y z x) (J:=fun x y z => dc p z x y)
    (d:=xdc h a b c) (e:=xdc h b c a) (f:=xdc h c a b) hx hy hz
    (by
      intro r u v hr hu hv
      refine ⟨⟨dcap ..,xdc_sound hp hr hu hv⟩,⟨?_,xdc_sound hp hu hv hr⟩,⟨?_,xdc_sound hp hv hr hu⟩⟩
      · simp_rw [← cap_rot p r _ v]
        exact dcap ..
      · simp_rw [cap_rot p _ r u]
        exact dcap ..)
  have f := (xcap_sound hp a.has_mid b.has_mid c.has_mid).add r
  rwa [add_sub_cancel] at f

theorem dom {a : Box} (h : domain a = true) (hx : Has a x) : 0 < x ∧ dot x ^ 2 < 1 := by
  simp only [domain,decide_eq_true_eq] at h
  have p := (rd_le.mpr h.1).trans hx.1
  have u := hx.2.trans (rd_le.mpr h.2)
  norm_num [rd,scale] at p u
  unfold dot
  have q : 0 < x := by linarith
  have t : x^2 < 4 := by nlinarith
  exact ⟨q,by nlinarith [mul_pos (sq_pos_of_pos q) (sub_pos.mpr t)]⟩

theorem root_sound (h : rootOK s a = true) (hx : Has a x) :
    0 < x ∧ Has s (√x) := by
  simp only [rootOK,decide_eq_true_eq] at h
  obtain ⟨l,u,d,e⟩ := h
  have lp : 0 < rd s.lo := div_pos (by exact_mod_cast l) spos
  have up : 0 < rd s.hi := lp.trans_le (rd_le.mpr u)
  have le : rd s.lo ^ 2 ≤ rd a.lo := by
    unfold rd
    rw [div_pow,pow_two (scale : ℝ),← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ spos).mpr (by rw [pow_two,mul_comm (a.lo:ℝ)]; exact_mod_cast d)) spos.le
  have ge : rd a.hi ≤ rd s.hi ^ 2 := by
    unfold rd
    rw [div_pow,pow_two (scale : ℝ),← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ spos).mpr (by rw [pow_two,mul_comm (a.hi:ℝ)]; exact_mod_cast e)) spos.le
  have xp := (sq_pos_of_pos lp).trans_le (le.trans hx.1)
  exact ⟨xp,(le_sqrt lp.le xp.le).mpr (le.trans hx.1), (sqrt_le_iff.mpr ⟨up.le,hx.2.trans ge⟩)⟩
end T31.Quad

-- The local theorem audit includes private lemmas.
