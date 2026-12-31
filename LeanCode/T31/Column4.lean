module
public import T31.Match4
public import T31.Axis4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

abbrev read168 := get 168
def Numerals (n x : ℕ) := Tight 168 n x ∧ ∀ r, r<n → read168 x r ≤ 2*unit
def stamp (i : ℕ) := 2^(120+12*i)
def baseN (p z y : ℕ) :=
  (ctr+U-at56 p 0)*unit + z*at56 p 2 - y*at56 p 1
def payN (p z y l h m k u v : ℕ) :=
  signedTerm (signedTerm (signedTerm (baseN p z y) (at56 p 3) l h)
    (at56 p 4) m k) (at56 p 5) u v

theorem cap_prod {x y : ℕ} (a : x≤2*unit) (b : y<2^56) : x*y ≤ 2*unit*2^56 :=
  Nat.mul_le_mul a b.le

theorem span_pay (p : ℕ) {z y : ℕ} (a : z≤2*unit) (b : y≤2*unit) :
    y*at56 p 1 ≤ (ctr+U-at56 p 0)*unit + z*at56 p 2 ∧
    4*(2*unit*2^56) ≤ baseN p z y ∧ baseN p z y < 2^98 := by
  have z1 := cap_prod a (show at56 p 2 < 2^56 from get_lt ..)
  have y1 := cap_prod b (show at56 p 1 < 2^56 from get_lt ..)
  have w : at56 p 0 < 2^56 := get_lt ..
  unfold baseN
  simp only [ctr,U,unit] at *
  omega

theorem step_pay {n w l h : ℕ} (a : l≤2*unit) (b : h≤2*unit) (c : w<2^56) :
    (w-U)*l ≤ 2*unit*2^56 ∧ n-2*unit*2^56 ≤ signedTerm n w l h ∧
    signedTerm n w l h ≤ n+2*unit*2^56 := by
  have p := cap_prod a (show w-U < 2^56 by omega)
  have q := cap_prod b (show U-w < 2^56 by unfold U;omega)
  rw [mul_comm l] at p
  rw [mul_comm h] at q
  change _ ∧ _ ≤ n+(U-w)*h-(w-U)*l ∧ n+(U-w)*h-(w-U)*l ≤ _
  omega

theorem pay_small (p : ℕ) {z y l h m k u v : ℕ}
    (az : z≤2*unit) (ay : y≤2*unit) (al : l≤2*unit) (ah : h≤2*unit)
    (am : m≤2*unit) (ak : k≤2*unit) (au : u≤2*unit) (av : v≤2*unit) :
    payN p z y l h m k u v < 2^99 := by
  have r := (span_pay p az ay).2.2
  have t := (step_pay (n:=baseN p z y) al ah (show at56 p 3 < 2^56 from get_lt ..)).2.2
  have s := (step_pay (n:=signedTerm (baseN p z y) (at56 p 3) l h)
     am ak (show at56 p 4 < 2^56 from get_lt ..)).2.2
  unfold payN
  apply lt_of_le_of_lt (step_pay au av (show at56 p 5 < 2^56 from get_lt ..)).2.2
  unfold unit at *
  omega

theorem pack_step {n w l h : ℕ} {a : ℕ → ℕ} (t : ℕ)
    (u : Numerals n l) (v : Numerals n h) (b : w<2^56)
    (safe : ∀ i, i<n → 2*unit*2^56 ≤ a i) :
    signedTerm (pack 168 n (fun i => t+a i)) w l h =
      pack 168 n (fun i => t+signedTerm (a i) w (read168 l i) (read168 h i)) := by
  change pack 168 n _ + (U-w)*h - (w-U)*l = _
  rw [mul_comm (U-w),mul_comm (w-U)]
  have uh := congrArg (· * (U-w)) (pack_get v.1).symm
  have ul := congrArg (· * (w-U)) (pack_get u.1).symm
  rw [uh,ul,pack_mul,pack_mul,pack_add]
  have ok (i) (hi : i<n) := (step_pay (n:=a i) (u.2 i hi) (v.2 i hi) b).1.trans (safe i hi)
  rw [pack_sub (by
    intro i hi
    have := ok i hi
    dsimp only [read168] at *
    rw [mul_comm]
    omega)]
  apply pack_eq
  intro i hi
  change t+a i+read168 h i*(U-w)-read168 l i*(w-U) = t+(a i+(U-w)*read168 h i-(w-U)*read168 l i)
  rw [mul_comm (read168 h i),mul_comm (read168 l i)]
  have := ok i hi
  omega

end
end T31.One.Lane
