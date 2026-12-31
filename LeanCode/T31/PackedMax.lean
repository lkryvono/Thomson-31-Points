module
public import T31.High4
public import T31.Quad4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def maxF (x y : ℕ → ℕ) (i : ℕ) := max (x i) (y i)
def gapF (x y : ℕ → ℕ) (i : ℕ) := 2*maxF x y i - (x i+y i)
def subF (x y : ℕ → ℕ) (i : ℕ) := x i - y i

variable {x y : ℕ → ℕ} {n : ℕ}
theorem hi_size (a : Fits 64 n x) (b : Fits 64 n y) : Fits 64 n (maxF x y) :=
  fun i h => max_lt (a i h) (b i h)
theorem gap_size (a : Fits 64 n x) (b : Fits 64 n y) : Fits 64 n (gapF x y) := by
  intro i h
  have := a i h
  have := b i h
  unfold gapF maxF
  omega
theorem sub_size {w : ℕ} (a : Fits w n x) (y : ℕ → ℕ) : Fits w n (subF x y) :=
  fun i hi => lt_of_le_of_lt (Nat.sub_le ..) (a i hi)
theorem pack_max (a : Fits 64 n x) (b : Fits 64 n y) :
    let u := pack 168 n x
    let v := pack 168 n y
    let m := bits (high4 (rep 168 n) u v) 64
    (u &&& m) + (v - (v &&& m)) = pack 168 n (maxF x y) := by
  dsimp only
  rw [high_exp (fits_to a (by decide)) (fits_to b (by decide)),bits_pick (by decide) a,bits_pick (by decide) b,
    pack_sub (by intro i h;split <;> omega),pack_add]
  apply pack_eq
  intro i hi
  simp only [cmpF,decide_eq_true_eq,maxF]
  split <;> omega

theorem pack_gap (x y : ℕ → ℕ) (n : ℕ) :
    2 * pack 168 n (maxF x y) - (pack 168 n x + pack 168 n y) = pack 168 n (gapF x y) := by
  rw [Nat.mul_comm,pack_mul,pack_add,pack_sub (by intro i hi;dsimp only [maxF];omega)]
  apply pack_eq
  exact fun i _ => by dsimp only [gapF];omega

theorem pack_m {k : ℕ → ℕ} (a : Fits 36 n k) (b : Fits 64 n x) :
    let u := pack 168 n k
    let v := pack 168 n x
    let m := bits (high4 (rep 168 n) u v) 64
    (u &&& m) - (v &&& m) = pack 168 n (subF k x) := by
  dsimp only
  rw [high_exp (fits_to a (by decide)) (fits_to b (by decide)),
    bits_pick (by decide) (fits_to a (by decide : 36 ≤ 64)),bits_pick (by decide) b,
    pack_sub (by intro i h; simp only [cmpF,decide_eq_true_eq];split <;> omega)]
  apply pack_eq
  intro i hi
  simp only [cmpF,decide_eq_true_eq,subF]
  split <;> omega

theorem safe_nat {x y z h : ℕ} (g : max x y ≤ z)
    (b : (h-(2*max x y-(x+y)))^2 ≤ 4*h*(z-max x y)) :
    SupportsQuad h x y z := by
  have v : ((max x y:ℕ):ℝ) = max (x:ℝ) y := by exact_mod_cast rfl
  have p := Nat.cast_le (α:=ℝ) |>.mpr b
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub g,Nat.cast_pow,v,Nat.cast_ofNat] at p
  have eq : ((2*max x y-(x+y):ℕ):ℝ) = |(x:ℝ)-y| := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,v]
    rcases le_total (x:ℝ) y with q|q
    · rw [max_eq_right q,abs_of_nonpos (sub_nonpos.mpr q)];ring
    rw [max_eq_left q,abs_of_nonneg (sub_nonneg.mpr q)];ring
  refine ⟨by exact_mod_cast g,?_⟩
  rw [← eq]
  rcases le_total h (2*max x y-(x+y)) with q|q
  · rw [max_eq_left (sub_nonpos.mpr (by exact_mod_cast q)),← v]
    have u : 0 ≤ (z:ℝ)-↑(max x y) := sub_nonneg.mpr (Nat.cast_le.mpr g)
    simpa using mul_nonneg (show (0:ℝ) ≤ 4*h by positivity) u
  rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast q)),← Nat.cast_sub q]
  exact p
end
end T31.One.Lane
