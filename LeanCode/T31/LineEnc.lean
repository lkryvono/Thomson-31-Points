module
public import T31.Line4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set
structure Tiny (a m : ℕ) : Prop where
  low : big ≤ a + 64*m
  high : a ≤ big + 64*m

variable {a b l r x y m : ℕ} {s : ℝ}

theorem Tiny.cap (u : Tiny a m) : |val a| ≤ (m:ℝ) := by
  obtain ⟨hl,hh⟩ := u
  have p := Nat.cast_le (α:=ℝ) |>.mpr hl
  have q := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at p q
  rw [val,abs_div,abs_of_pos scale_pos,div_le_iff₀ scale_pos,abs_le]
  norm_num [scale]
  constructor <;> linarith only [p,q,Nat.cast_nonneg (α:=ℝ) m]

theorem tiny_rise (u : Tiny a m) (v : Tiny b m) (p : 128+l≤r) :
    |rise l r a b| ≤ (m:ℝ) := by
  have h : (128:ℝ) + l ≤ r := by exact_mod_cast p
  have e : (0:ℝ) < r-l := by linarith only [h]
  rw [rise,abs_div,abs_of_pos e,div_le_iff₀ e,abs_le]
  have z := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m (α:=ℝ))
  have g : (b:ℝ) ≤ a + 128*m := by
    exact_mod_cast (show b ≤ a + 128*m by have := u.low;have := v.high;omega)
  have f : (a:ℝ) ≤ b + 128*m := by
    exact_mod_cast (show a ≤ b + 128*m by have := v.low;have := u.high;omega)
  constructor <;> linarith only [f,g,z]

theorem mix_in' {t x y u v : ℝ} (ht : inside t) (u0 : x≤u ∧ u≤y) (u1 : x≤v ∧ v≤y) :
    x ≤ mixR t u v ∧ mixR t u v ≤ y := by
  have K := sub_nonneg.mpr ht.2
  unfold mixR
  constructor
  · linarith only [mul_le_mul_of_nonneg_left u0.1 K,mul_le_mul_of_nonneg_left u1.1 ht.1]
  linarith only [mul_le_mul_of_nonneg_left u0.2 K,mul_le_mul_of_nonneg_left u1.2 ht.1]

theorem tiny_ext (u : Tiny a m) (v : Tiny b m) (p : l<r)
    (hs : s ∈ Icc (measuredP l) (measuredP r)) :
    |(ext l r a b).v s| ≤ (m:ℝ) := by
  obtain ⟨t,ht,eq⟩ := mix_exists hs.1 hs.2
  rw [← eq,ext_mix a b p]
  apply abs_le.mpr
  apply mix_in' ht (abs_le.mp u.cap) (abs_le.mp v.cap)

theorem extSlope (u : Tiny a m) (v : Tiny b m) (p : 128+l≤r) (z : m ≤ 10^44) :
    E (linear l r x y a b).v (rise l r a b) m := by
  have cap := tiny_rise u v p
  have w : 0 < r-l := by omega
  have e : (↑(big*(r-l)+b*unit-a*unit:ℕ):ℝ) = ((big:ℝ)+scale*rise l r a b)*↑(r-l:ℕ) := by
    have H := mul_nonneg (nonneg cap z) (Nat.cast_nonneg (r-l) (α:=ℝ))
    have R : ((big:ℝ)+scale*rise l r a b)*↑(r-l:ℕ) =
        (↑(big*(r-l)+b*unit:ℕ):ℝ) - ↑(a*unit:ℕ) := by
      have g : (r:ℝ)-l ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr (show l<r by omega))).ne'
      rw [rise,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,unit_cast,
        Nat.cast_sub (show l≤r by omega)]
      field_simp
      ring
    rw [R] at H ⊢
    exact Nat.cast_sub (Nat.cast_le (α:=ℝ) |>.mp (sub_nonneg.mp H))
  exact ⟨enclose_div w e.le e.ge,cap⟩

end
end T31.One.Lane.Fix
