module
public import T31.Rad32

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

theorem force_id (x : ℕ) (f : ℕ → ℕ) : forceN x f = f x := rfl
theorem bits_formula (x k : ℕ) : bits x k = x * (2^k-1) := by
  change x <<< k - x = _
  rw [Nat.shiftLeft_eq,Nat.mul_sub,Nat.mul_one]
theorem one4 (n : ℕ) : ones4 n = rep 168 n := by
  change ((1 <<< (168*n))-1)/((1 <<< 168)-1) = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul]
  rfl
theorem get_bit (w x i k : ℕ) :
    (get w x i).testBit k = (decide (k<w) && x.testBit (w*i+k)) := by
  change ((x >>> (w*i)) &&& ((1 <<< w)-1)).testBit k = _
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem get_and (w x y i : ℕ) :
    get w (x &&& y) i = get w x i &&& get w y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [get_bit,Nat.testBit_and];cases decide (k<w) <;> simp
theorem get_or (w x y i : ℕ) :
    get w (x ||| y) i = get w x i ||| get w y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [get_bit,Nat.testBit_or];cases decide (k<w) <;> simp
theorem get_xor (w x y i : ℕ) :
    get w (x ^^^ y) i = get w x i ^^^ get w y i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [get_bit,Nat.testBit_xor];cases decide (k<w) <;> simp
theorem get_sr (w x i s : ℕ) : get w (x >>> (w*s)) i = get w x (i+s) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [get_bit,get_bit,Nat.testBit_shiftRight,show w*s+(w*i+k)=w*(i+s)+k by ring]

theorem get_sl (w x i s : ℕ) :
    get w (x <<< (w*s)) i = if s ≤ i then get w x (i-s) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [get_bit,Nat.testBit_shiftLeft]
  split
  · rename_i h
    have e := Nat.mul_le_mul_left w h
    rw [get_bit,Nat.mul_sub,show w*i+k-w*s=w*i-w*s+k by omega,decide_eq_true (by omega : w*i+k≥w*s)]
    simp
  rename_i h
  by_cases a : k<w
  · have e := Nat.mul_le_mul_left w (show i+1≤s by omega)
    rw [Nat.mul_add,mul_one] at e
    simp [show ¬w*i+k ≥ w*s by omega]
  simp [a]

theorem get_none {w x n : ℕ} (u : Tight w n x) (i : ℕ) (h : n ≤ i) :
    get w x i = 0 := by
  rw [get,fetch,Nat.div_eq_of_lt (lt_of_lt_of_le u (Nat.pow_le_pow_right (by positivity) h))]
  simp

theorem get_sub (w x n i j : ℕ) (hj : j < n) :
    get w (atN x (w*n) i) j = get w x (n*i+j) := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (get w (get (w*n) x i) j).testBit k = _
  simp only [get_bit]
  by_cases hk : k<w
  · have u := Nat.mul_le_mul_left w (show j+1≤n by omega)
    rw [mul_add,mul_one] at u
    simp [hk, show w*j+k < w*n by omega,show w*n*i+(w*j+k)=w*(n*i+j)+k by ring]
  simp [hk]

theorem fits_to {n a w : ℕ} {f : ℕ → ℕ} (p : Fits a n f) (h : a ≤ w) :
    Fits w n f := fun _ hi => lt_of_lt_of_le (p _ hi) (Nat.pow_le_pow_right (by decide) h)

end
end T31.One.Lane
