module
public import T31.OrbitBounds
public import T31.OrbitCheck

@[expose] public section

/-! Interpretation of the calculated intervals on normalized directions,
the projected force and its Jacobian. -/
namespace T31.Orbit
open CAP.Interval Finset Thomson31 T31.Root
noncomputable section
set_option maxHeartbeats 600000
variable {r : ℕ} {d : Parameters}
abbrev Fits (r : ℕ) (d : Parameters) := Near ((r:ℝ)/2^p) d

theorem u_has (hd : Fits r d) (i : I) (k : K) : Has (u r i k) (raw d i k) := by
  rw [R.raw_apply,u,select,R.pick]
  by_cases h : code i k < 10
  · rw [dif_pos h,dif_pos h]
    exact box_has hd _
  rw [dif_neg h,dif_neg h]
  split
  · exact one_has
  · simpa only [zero_sub] using! fsub_sound zero_has one_has

theorem ip_has {a b : K → Ball} {v w : K → ℝ} (ha : ∀ k, Has (a k) (v k))
    (hb : ∀ k, Has (b k) (w k)) : Has (ip a b) (R.ip v w) :=
  sumF_has fun k => fmul_sound (ha k) (hb k)

theorem len_has (hd : Fits r d) (i : I) : Has (len r i) ‖raw d i‖⁻¹ := by
  rw [← R.inv_norm]
  exact rsqrt_has (ip_has (u_has hd i) (u_has hd i))

theorem x_has (hd : Fits r d) (i : I) (k : K) : Has (x r i k) (X d i k) :=
  fmul_sound (len_has hd i) (u_has hd i k)

theorem q_has (hd : Fits r d) (i j : I) : Has (qv r i j) (R.q d i j) := by
  rw [R.q_eq]
  have e (k) : Has (dif (x r i) (x r j) k) (R.dif (X d i) (X d j) k) :=
    fsub_sound (x_has hd i k) (x_has hd j k)
  exact rsqrt_has (ip_has e e)

theorem regular (hd : Fits wide d) : IsConfiguration (X d) := by
  have ok (i : I) := allF_spec checked_regular i
  constructor
  · intro i
    have h := ok i
    rw [Bool.and_eq_true] at h
    have hp := rsqrt_pos (ip_has (u_has hd i) (u_has hd i)) h.1
    apply norm_smul_inv_norm
    intro ez
    simp [ez,R.ip] at hp
  · intro i j he
    by_contra ne
    have h := ok i
    rw [Bool.and_eq_true] at h
    have qok := allF_spec h.2 j
    simp only [beq_iff_eq,Bool.or_eq_true,ne,false_or] at qok
    have e (k) : Has (dif (x wide i) (x wide j) k) (R.dif (X d i) (X d j) k) :=
      fsub_sound (x_has hd i k) (x_has hd j k)
    have hp := rsqrt_pos (ip_has e e) qok
    simp [he,R.ip,R.dif] at hp

theorem du_has (b : A) (i : I) (k : K) : Has (du b i k) (R.du b i k) := by
  unfold du R.du
  split
  · exact one_has
  · exact zero_has

theorem dx_has (hd : Fits wide d) (b : A) (i : I) (k : K) :
    Has (dx b i k) (R.dx d b i k) :=
  fmul_sound (len_has hd i) (fsub_sound (du_has b i k)
    (fmul_sound (ip_has (x_has hd i) (du_has b i)) (x_has hd i k)))

theorem cube_has {v : ℝ} {a : Ball} (h : Has a v) : Has (mul (mul a a) a) (v^3) := by
  rw [pow_succ,sq]
  exact fmul_sound (fmul_sound h h) h

theorem f_has (hd : Fits r d) (i j : I) (k : K) : Has (force r i j k) (R.f d i j k) :=
  fmul_sound (cube_has (q_has hd i j)) (fsub_sound (x_has hd j k)
    (fmul_sound (ip_has (x_has hd i) (x_has hd j)) (x_has hd i k)))

theorem dq_has (hd : Fits wide d) (b : A) (i j : I) :
    Has (dqv b i j) (R.dq d b i j) := by
  have e (k) : Has (dif (x wide i) (x wide j) k) (R.dif (X d i) (X d j) k) :=
    fsub_sound (x_has hd i k) (x_has hd j k)
  have e' (k) : Has (dif (dx b i) (dx b j) k) (R.dif (R.dx d b i) (R.dx d b j) k) :=
    fsub_sound (dx_has hd b i k) (dx_has hd b j k)
  rw [R.dq,←zero_sub]
  exact fmul_sound (fsub_sound zero_has (cube_has (q_has hd i j))) (ip_has e e')

theorem df_has (hd : Fits wide d) (b : A) (i j : I) (k : K) :
    Has (dforce b i j k) (R.df d b i j k) := by
  have hq := q_has hd i j
  have hdt := fadd_sound (ip_has (dx_has hd b i) (x_has hd j))
    (ip_has (x_has hd i) (dx_has hd b j))
  have ht := ip_has (x_has hd i) (x_has hd j)
  have hv := fsub_sound (x_has hd j k) (fmul_sound ht (x_has hd i k))
  have hdv := fsub_sound (dx_has hd b j k) (fadd_sound (fmul_sound hdt (x_has hd i k))
    (fmul_sound ht (dx_has hd b i k)))
  have hz := fmul_sound (fmul_sound hq hq) (dq_has hd b i j)
  have h3 := fadd_sound (fadd_sound hz hz) hz
  rw [show ∀ x y : ℝ, x*x*y+x*x*y+x*x*y = 3*x^2*y by intros;ring] at h3
  exact fadd_sound (fmul_sound h3 hv) (fmul_sound (cube_has hq) hdv)

theorem center_fits : Fits 0 center := by
  intro a
  simp

theorem force0_has (a : A) : Has (force0 a) (R.F center a) := by
  simp only [force0,R.F,R.row]
  apply sumF_has
  intro j
  split
  · exact zero_has
  · exact f_has center_fits _ _ _

theorem jac_has (hd : Fits wide d) (a b : A) : Has (jac a b) (R.J d a b) := by
  simp only [jac,R.J]
  apply sumF_has
  intro j
  split
  · exact zero_has
  · exact df_has hd _ _ _ _

end
end T31.Orbit

-- The local theorem audit includes private lemmas.
