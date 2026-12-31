module
public import T31.CellLower
public import T31.Speed

@[expose] public section
namespace T31.Fix
open Speed
noncomputable section

def sc : ℝ := 10^10
theorem pos : 0 < sc := by norm_num [sc]
theorem castS : (Speed.S:ℝ) = sc := by norm_num [Speed.S,sc]
def v (n : ℕ) : ℝ := ((n:ℝ) - C)/sc
def w (n : ℕ) : ℝ := (n:ℝ)/sc

variable {a b d : ℕ}
theorem mono (h : a ≤ b) : v a ≤ v b := by
  unfold v
  apply div_le_div_of_nonneg_right _ pos.le
  gcongr

@[simp] theorem bias : v C = 0 := by simp [v]
@[simp] theorem one : v Speed.unit = 1 := by norm_num [v,sc,Speed.unit,C]
theorem nonneg (h : C ≤ a) : 0 ≤ v a := bias ▸ mono h
theorem nonpos (h : a ≤ C) : v a ≤ 0 := (mono h).trans_eq bias
theorem positive (h : C < a) : 0 < v a := by
  exact div_pos (sub_pos.mpr (by exact_mod_cast h)) pos
theorem v_cast (a : ℕ) : v a * sc = (a:ℝ) - C := div_mul_cancel₀ _ pos.ne'
theorem v_add (a : ℕ) : v (C+a) = w a := by simp [v,w]
theorem w_eq (h : C ≤ a) : w (a-C) = v a := by rw [v,w,Nat.cast_sub h]

theorem vx (a b : ℕ) : v (mx a b) = max (v a) (v b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right (mono h)]; congr 1; change a+(b-a) = _; omega
  · rw [max_eq_left (mono h)]; congr 1; change a+(b-a) = _; omega
theorem vn (a b : ℕ) : v (mn a b) = min (v a) (v b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left (mono h)]; congr 1; change a-(a-b) = _; omega
  · rw [min_eq_right (mono h)]; congr 1; change a-(a-b) = _; omega

theorem cast_sub (h : 0 < a-b) : ((a-b:ℕ):ℝ) = (a:ℝ)-b :=
  Nat.cast_sub (by omega)
theorem cast_ge (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]; exact_mod_cast (show a ≤ a-b+b by omega)

theorem plus_lo (h : 0 < plus a b) : v (plus a b) = v a + v b := by
  change 0 < a+b-C at h
  change v (a+b-C) = _
  rw [v,cast_sub h,Nat.cast_add,v,v]; ring
theorem plus_hi (a b : ℕ) : v a + v b ≤ v (plus a b) := by
  change v a + v b ≤ v (a+b-C)
  simp only [v,← add_div]
  apply div_le_div_of_nonneg_right _ pos.le
  have t := cast_ge (a+b) C
  rw [Nat.cast_add] at t
  linarith only [t]
theorem minus_lo (h : 0 < minus a b) : v (minus a b) = v a - v b := by
  change 0 < C+a-b at h
  change v (C+a-b) = _
  rw [v,cast_sub h,Nat.cast_add,v,v]; ring
theorem minus_hi (a b : ℕ) : v a - v b ≤ v (minus a b) := by
  change v a - v b ≤ v (C+a-b)
  simp only [v,← sub_div]
  apply div_le_div_of_nonneg_right _ pos.le
  have t := cast_ge (C+a) b
  rw [Nat.cast_add] at t
  linarith only [t]
theorem opp_lo (h : 0 < opp a) : v (opp a) = -v a := by
  change 0 < C+C-a at h
  change v (C+C-a) = _
  rw [v,cast_sub h,Nat.cast_add,v]; ring
theorem opp_hi (a : ℕ) : -v a ≤ v (opp a) := by
  change -v a ≤ v (C+C-a)
  rw [v,v,← neg_div]
  apply div_le_div_of_nonneg_right _ pos.le
  have t := cast_ge (C+C) a
  rw [Nat.cast_add] at t
  linarith only [t]

theorem div_lo (a b : ℕ) : ((a/b:ℕ):ℝ)*b ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a b
theorem div_hi (a : ℕ) (h : 0 < b) : (a:ℝ) ≤ (above a b:ℝ)*b := by
  suffices a ≤ above a b*b by exact_mod_cast this
  change a ≤ ((a+(b-1))/b)*b
  have := Nat.mod_add_div (a+(b-1)) b
  rw [Nat.mul_comm b] at this
  have := Nat.mod_lt (a+(b-1)) h
  omega

theorem raw_id (a b : ℕ) :
    (a:ℝ)*b + C*(Speed.unit:ℝ) - C*((a:ℝ)+b) =
    (v a * v b * sc + C) * sc := by
  have e : (Speed.unit:ℝ) = C + sc := by norm_num [Speed.unit,C,sc]
  rw [e,v,v]
  have := pos
  field_simp
  ring

theorem prod_lo (h : 0 < raw a b) : v (lower a b) ≤ v a*v b := by
  have t := div_lo (raw a b) Speed.S
  rw [castS] at t
  change ((lower a b:ℝ))*sc ≤ _ at t
  have e : (raw a b:ℝ) = (v a*v b*sc+C)*sc := by
    rw [← raw_id]
    change 0 < (a*b+C*Speed.unit)-C*(a+b) at h
    change (((a*b+C*Speed.unit)-C*(a+b):ℕ):ℝ) = _
    rw [cast_sub h]
    push_cast
    rfl
  rw [e] at t
  have ht := le_of_mul_le_mul_right t pos
  rw [v, div_le_iff₀ pos]
  linarith only [ht]
theorem prod_hi (a b : ℕ) : v a*v b ≤ v (upper a b) := by
  have t := div_hi (raw a b) (by decide : 0 < Speed.S)
  rw [castS] at t
  change _ ≤ (upper a b:ℝ)*sc at t
  have e : (v a*v b*sc+C)*sc ≤ (raw a b:ℝ) := by
    rw [← raw_id]
    have g := cast_ge (a*b+C*Speed.unit) (C*(a+b))
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_add] at g
    exact g
  have ht := le_of_mul_le_mul_right (e.trans t) pos
  change _ ≤ ((upper a b:ℝ)-C)/sc
  rw [le_div_iff₀ pos]
  linarith only [ht]
end
end T31.Fix
