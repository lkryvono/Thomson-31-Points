module
public import T31.Digits
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Finset Cert
noncomputable section

def pack (w n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, (2^w)^i * f i
def get (w x i : ℕ) := atN x w i
def Tight (w n x : ℕ) := x < (2^w)^n
def rep (w n : ℕ) := ((2^w)^n-1)/(2^w-1)
def Fits (w n : ℕ) (f : ℕ → ℕ) := ∀ i, i<n → f i < 2^w
variable {w n x y k : ℕ} {f g : ℕ → ℕ}

theorem sum_unroll (w n x : ℕ) :
    pack w n (get w x) = x % (2^w)^n := by
  induction n with
  | zero => simp [pack,Nat.mod_one]
  | succ n ih =>
    rw [pack,sum_range_succ,← pack,ih,pow_succ,Nat.mod_mul,get,fetch]

theorem pack_get (h : Tight w n x) : pack w n (get w x) = x :=
  (sum_unroll _ _ _).trans (Nat.mod_eq_of_lt h)
theorem get_lt (w x i : ℕ) : get w x i < 2^w := fetch_lt .. 
theorem get0 (w x : ℕ) : get w x 0 = x % 2^w := by rw [get,fetch,pow_zero,Nat.div_one]
theorem getS (w x i : ℕ) : get w x (i+1) = get w (x / 2^w) i := by
  rw [get,get,fetch,fetch,pow_succ',Nat.div_div_eq_div_mul]

theorem packS (w n : ℕ) (f : ℕ → ℕ) :
    pack w (n+1) f = f 0 + 2^w * pack w n (fun i => f (i+1)) := by
  simp only [pack,sum_range_succ',pow_zero,one_mul,mul_sum,pow_succ',mul_assoc]
  exact add_comm _ _

theorem get_pack (h : Fits w n f) (j : ℕ) (hj : j<n) :
    get w (pack w n f) j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    rw [packS]
    cases j with
    | zero => rw [get0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ j =>
      rw [getS,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      exact ih (fun i hi => h (i+1) (by omega)) j (by omega)

theorem tight_pack (h : Fits w n f) : Tight w n (pack w n f) := by
  unfold Tight
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [packS,pow_succ']
    apply lt_of_lt_of_le (Nat.add_lt_add_right (h 0 (by omega)) _)
    rw [add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (ih (fun i hi => h (i+1) (by omega)))

theorem rep_eq (hw : 0<w) (n : ℕ) : rep w n = pack w n (fun _ => 1) := by
  have a : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  rw [rep,← geom_sum_mul_of_one_le a.le,Nat.mul_div_cancel _ (by omega)]
  simp [pack]

theorem rep_mul (hw : 0<w) (n c : ℕ) : rep w n * c = pack w n (fun _ => c) := by
  simp [rep_eq hw,pack,sum_mul]

theorem pack_eq (p : ∀ i, i < n → f i = g i) : pack w n f = pack w n g :=
  sum_congr rfl fun i h => congrArg (fun z => (2^w)^i*z) (p i (mem_range.mp h))
theorem pack_add (n w : ℕ) (f g : ℕ → ℕ) :
    pack w n f + pack w n g = pack w n (fun i => f i + g i) := by
  simp [pack,mul_add,sum_add_distrib]
theorem pack_mul (n w : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    pack w n f * a = pack w n (fun i => f i * a) := by simp [pack,sum_mul,mul_assoc]
theorem pack_sub (h : ∀ i, i<n → g i ≤ f i) :
    pack w n f - pack w n g = pack w n (fun i => f i - g i) := by
  have z : pack w n f = pack w n (fun i => f i - g i) + pack w n g := by
    rw [pack_add]; exact pack_eq fun i hi => (Nat.sub_add_cancel (h i hi)).symm
  rw [z,Nat.add_sub_cancel]
theorem pack_and (h : Fits w n f) (k : Fits w n g) :
    pack w n f &&& pack w n g = pack w n (fun i => f i &&& g i) := by
  have l := tight_pack h
  have a : Tight w n (pack w n f &&& pack w n g) := lt_of_le_of_lt Nat.and_le_left l
  apply Eq.trans (pack_get a).symm
  refine pack_eq fun i hi => ?_
  have e : ∀ x y, get w (x &&& y) i = get w x i &&& get w y i := by
    intro x y
    simp only [get,fetch,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  rw [e,get_pack h i hi,get_pack k i hi]
end
end T31.One.Lane
