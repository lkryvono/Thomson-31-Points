module
public import T31.OrbitRoot

@[expose] public section

/-! Energy and Gram enclosures in the actual order of the public orbit family. -/
namespace T31.Orbit
open CAP.Interval Finset Thomson31 T31.Root
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

theorem energy_has {d : Parameters} (hd : IsReference d) : Has energyB (E (X d)) := by
  rw [E_eq]
  unfold energyB energy
  apply sumF_has
  intro i
  apply sumF_has
  intro j
  split
  · exact q_has (fit_small (reference_near hd)) _ _
  · exact zero_has

theorem value_from_test {b : Ball} {v : ℝ} (hv : Has b v) (ok : b.2.2 = true)
    (lo : 3855308380632994252049248 * scale ≤ (b.1-bias-b.2.1)*10^22)
    (hi : (b.1+b.2.1-bias)*10^22 ≤ 3855308380632994252049249 * scale) :
    3855308380632994252049248 / 10^22 ≤ v ∧ v ≤ 3855308380632994252049249 / 10^22 := by
  have sp : 0 < scale := by decide +kernel
  have hlo : 0 < b.1-bias-b.2.1 :=
    Nat.pos_of_ne_zero fun eq => by rw [eq,zero_mul] at lo; exact (by positivity : 0 < 3855308380632994252049248 * scale).not_ge lo
  have h1 : bias ≤ b.1 := by omega
  have h2 : b.2.1 ≤ b.1-bias := by omega
  have h3 : bias ≤ b.1+b.2.1 := by omega
  have low : (3855308380632994252049248:ℝ) * scale ≤ ((b.1-bias-b.2.1:ℕ):ℝ)*10^22 := by exact_mod_cast lo
  have high : ((b.1+b.2.1-bias:ℕ):ℝ)*10^22 ≤ (3855308380632994252049249:ℝ)*scale := by exact_mod_cast hi
  rw [scale_eq,Nat.cast_sub h2,Nat.cast_sub h1] at low
  rw [scale_eq,Nat.cast_sub h3,Nat.cast_add] at high
  have e := hv ok
  unfold Enc at e
  rw [abs_le] at e
  have h : (0:ℝ) < 2^p := by positivity
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ h
    linarith
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ h
    linarith

theorem energy_bounds {d : Parameters} (hd : IsReference d) :
    3855308380632994252049248 / 10^22 ≤ E (X d) ∧ E (X d) ≤ 3855308380632994252049249 / 10^22 := by
  have h := checked_energy
  simp only [energyTest,Bool.and_eq_true] at h
  exact value_from_test (energy_has hd) h.1.1 (Nat.le_of_ble_eq_true h.1.2) (Nat.le_of_ble_eq_true h.2)

theorem ceiling {d : Parameters} (hd : IsReference d) : E (X d) < 385.530838064 :=
  (energy_bounds hd).2.trans_lt (by norm_num)

theorem minimum_ceiling {Y : Config} (hy : minimizes Y) : energy Y < 385.530838064 := by
  obtain ⟨d,hd,_⟩ := exists_unique_reference
  apply (hy.2 _ ((admissible_iff _).mpr hd.2.1)).trans_lt
  rw [← E_eq]
  exact ceiling hd

def gramInt (i j : I) : ℤ := (gram i.val j.val : ℤ) - 137438953472

theorem gram_from_test {b : Ball} {v : ℝ} {c : ℕ} (h : Has b v) (ok : b.2.2 = true)
    (e : magnitude (10^11*b.1 + 137438953472*scale) (10^11*bias + c*scale) +
      10^11*b.2.1 < scale) :
    |10^11*v - ((c : ℝ) - 137438953472)| < 1 := by
  have ee : ((magnitude (10^11*b.1 + 137438953472*scale) (10^11*bias + c*scale)) : ℝ) +
      10^11*b.2.1 < scale := by exact_mod_cast e
  rw [mag_cast] at ee
  push_cast at ee
  rw [scale_eq] at ee
  rw [abs_lt]
  obtain ⟨l,u⟩ := abs_le.mp (h ok)
  have ep := (le_abs_self _).trans_lt (lt_sub_iff_add_lt.mpr ee)
  have en := (neg_le_abs _).trans_lt (lt_sub_iff_add_lt.mpr ee)
  have hp : (0:ℝ)<2^p := by positivity
  constructor <;> apply lt_of_mul_lt_mul_right _ hp.le <;> linarith

theorem gram_close {d : Parameters} (hd : IsReference d) (i j : I) (ne : i ≠ j) :
    |10^11 * ⟪X d i, X d j⟫ - (gramInt i j : ℝ)| < 1 := by
  have e := allF_spec (allF_spec checked_gram i) j
  simp only [Bool.or_eq_true,beq_iff_eq,ne,false_or,Bool.and_eq_true] at e
  rw [R.inner_ip,gramInt]
  push_cast
  have hs := fit_small (reference_near hd)
  exact gram_from_test (ip_has (x_has hs i) (x_has hs j)) e.1 (Nat.blt_eq.mp e.2)

end
end T31.Orbit

-- The local theorem audit includes private lemmas.
