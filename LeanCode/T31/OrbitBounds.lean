module
public import T31.OrbitKernel
public import T31.OrbitReal
public import T31.CAP.Interval.Ball

@[expose] public section

/-! Soundness of the primitive interval operations and the two orbit boxes. -/
namespace T31.Orbit
open CAP.Interval Finset Thomson31 T31.Root
noncomputable section
abbrev Has := FEnc p bias

theorem all_spec {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allN n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hl,hr⟩ := h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact hr
    · exact ih hl e

theorem allF_spec {n : ℕ} [NeZero n] {f : Fin n → Bool} (h : allF f = true)
    (i : Fin n) : f i = true := by
  have he : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [he] using all_spec h i.isLt

theorem sumN_cast (n : ℕ) (f : ℕ → ℕ) :
    (sumN n f : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    change ((sumN n f + f n : ℕ) : ℝ) = _
    rw [Nat.cast_add,ih,Fin.sum_univ_castSucc]
    rfl

theorem zero_has : Has zero 0 := by
  intro _
  simp [zero,Enc]

theorem one_has : Has one 1 := by
  intro _
  simp [one,Enc,scale,Nat.one_shiftLeft]

theorem sum_has (n : ℕ) {f : ℕ → Ball} {v : Fin n → ℝ}
    (h : ∀ i : Fin n, Has (f i.val) (v i)) : Has (sumBalls n f) (∑ i, v i) := by
  induction n with
  | zero => rw [Fin.sum_univ_zero]; exact zero_has
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact fadd_sound (ih (v := fun i => v i.castSucc) (fun i => h i.castSucc)) (h (Fin.last n))

theorem sumF_has {n : ℕ} [NeZero n] {f : Fin n → Ball} {v : Fin n → ℝ}
    (h : ∀ i, Has (f i) (v i)) : Has (sumF f) (∑ i, v i) := by
  apply sum_has
  intro i
  rw [show Fin.ofNat n i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]
  exact h i

theorem scale_eq : (scale : ℝ) = 2^p := by simp [scale,Nat.one_shiftLeft]

theorem mag_cast (x y : ℕ) : (magnitude x y : ℝ) = |(x : ℝ) - y| := by
  change ((x - y + (y - x) : ℕ) : ℝ) = _
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem mag_bound {b : Ball} {v : ℝ} (h : Has b v) (ok : b.2.2 = true) :
    |v| ≤ (mag b : ℝ)/2^p := by
  rw [le_div_iff₀ (by positivity),← abs_of_pos (by positivity : (0:ℝ) < 2^p),←abs_mul]
  change _ ≤ ((magnitude b.1 bias + b.2.1 : ℕ) : ℝ)
  rw [Nat.cast_add,mag_cast]
  have e := (abs_add_le ((b.1 : ℝ) - bias) (v * 2^p - ((b.1 : ℝ) - bias))).trans
    (add_le_add le_rfl (h ok))
  rwa [add_sub_cancel] at e

theorem int_eq (z : ℤ) (ok : (intBall z).2.2 = true) :
    ((intBall z).1 : ℝ) - bias = z := by
  change Nat.ble (-z).toNat (bias + z.toNat) = true at ok
  change ((bias + z.toNat - (-z).toNat : ℕ) : ℝ) - bias = z
  rw [Nat.cast_sub (Nat.le_of_ble_eq_true ok),Nat.cast_add]
  cases z <;> simp

theorem int_has (z : ℤ) : Has (intBall z) (z / (2^p : ℝ)) := by
  intro ok
  unfold Enc
  rw [int_eq _ ok,div_mul_cancel₀ _ (by positivity),sub_self,abs_zero]
  exact Nat.cast_nonneg _

theorem rsqrt_has {b : Ball} {v : ℝ} (h : Has b v) : Has (rsqrt b) (Real.sqrt v)⁻¹ :=
  finv_sound (fsqrt_sound h)

theorem rsqrt_pos {b : Ball} {v : ℝ} (h : Has b v) (ok : (rsqrt b).2.2 = true) : 0 < v :=
  fsqrt_pos h ((withFlag_ok ok).2)

def center (a : A) : ℝ := centerInt a / (2^p : ℝ)
def B (a k : A) : ℝ := inverseInt a k / (2^p : ℝ)
def Near (r : ℝ) (d : Parameters) := ∀ a, |d a - center a| ≤ r

theorem box_has {r : ℕ} {d : Parameters} (hd : Near ((r:ℝ) / 2^p) d) (a : A) :
    Has (box r a) (d a) := by
  intro ok
  change |d a * 2^p - ((intBall (centerInt a)).1 - (bias:ℝ))| ≤ r
  rw [int_eq _ ok]
  have h := (le_div_iff₀ (by positivity : (0:ℝ)<2^p)).mp (hd a)
  rwa [← abs_of_pos (by positivity : (0:ℝ)<2^p),← abs_mul,
    sub_mul,center,div_mul_cancel₀ _ (by positivity)] at h

end
end T31.Orbit

-- The local theorem audit includes private lemmas.
