module
public import T31.R6.Pieces

@[expose] public section

namespace T31.Rims
open Face Two Outer
set_option maxHeartbeats 1300000
abbrev scaleZ : ℤ := 10000000000
noncomputable def dec (x : ℤ) := (x:ℝ) / P16.S

def node (x : ℤ) (p : Poly) := decide (0 ≤ (Kron.expand x scaleZ p).1)
def strip (a b : ℤ) (p : Poly) (k : ℕ := 1700) :=
  Kron.test p k scaleZ a [b]

theorem node_ok {x : ℤ} {p : Poly} (h : node x p = true) : 0 ≤ ev p (dec x) := by
  have q := (Kron.expand_ok [x] [scaleZ] p 0).1
  simp only [Kron.val,zero_mul,add_zero] at q
  have h0 : 0 ≤ Kron.val 0 (hom [x] [scaleZ] p).1 := by rw [q]; exact of_decide_eq_true h
  have z : 0 ≤ ev (hom [x] [scaleZ] p).1 ((0:ℤ):ℝ) := by rw [Kron.val_eq];exact Int.cast_nonneg h0
  rw [hom_fst [x] [scaleZ] p _ (y:=dec x) (by norm_num [scaleZ,dec,P16.S];ring)] at z
  norm_num [scaleZ] at z
  exact z

theorem strip_ok {a b : ℤ} {r : ℝ} {p : Poly} {k : ℕ} (h : strip a b p k = true)
    (lo : dec a ≤ r) (hi : r ≤ dec b) : 0 ≤ ev p r := by
  have l := (div_le_iff₀ P16.pos).mp lo
  have u := (le_div_iff₀ P16.pos).mp hi
  rw [mul_comm] at l u
  refine Kron.test_ok (by decide : 0 < scaleZ) h ?_ ?_
  · norm_num [scaleZ];norm_num [P16.S] at l;exact l
  · norm_num [scaleZ,Two.last];norm_num [P16.S] at u;exact u

namespace RP
def below (p : RP) (n : ℤ) := Two.sub p.n [n*p.den]
def above (p : RP) (n : ℤ) := Two.sub [n*p.den] p.n
def belowInv (p : RP) (n : ℤ) := scaleZ * p.den :: smul 2 (p.below n)
def aboveInv (p : RP) (n : ℤ) := -scaleZ * p.den :: 0 :: 0 :: p.above n

variable {p : RP} {n : ℤ} {r : ℝ}
theorem below_ok (h : 0 ≤ ev (p.below n) r) : (n:ℝ) ≤ p.atR r := by
  simp only [below,ev_sub,ev_cons,ev_nil,Int.cast_mul,Int.cast_natCast,mul_zero,add_zero] at h
  exact (le_div_iff₀ p.posR).mpr (sub_nonneg.mp h)
theorem above_ok (h : 0 ≤ ev (p.above n) r) : p.atR r ≤ n := by
  simp only [above,ev_sub,ev_cons,ev_nil,Int.cast_mul,Int.cast_natCast,mul_zero,add_zero] at h
  exact (div_le_iff₀ p.posR).mpr (sub_nonneg.mp h)
theorem belowInv_ok (h : 0 ≤ ev (p.belowInv n) r) (hr : 0 < r) :
    (n:ℝ) ≤ p.atR r + P16.S/2*r⁻¹ := by
  simp only [belowInv,below,ev_sub,ev_smul,ev_cons,ev_nil,Int.cast_mul,
    Int.cast_natCast,mul_zero,add_zero] at h
  norm_num [scaleZ] at h
  rw [atR]
  have hpos := p.posR
  field_simp
  unfold P16.S;linarith
theorem aboveInv_ok (h : 0 ≤ ev (p.aboveInv n) r) (hr : 0 < r) :
    p.atR r + P16.S / r^3 ≤ n := by
  simp only [aboveInv,above,ev_sub,ev_cons,ev_nil,Int.cast_mul,
    Int.cast_natCast,mul_zero,add_zero] at h
  norm_num [scaleZ] at h
  rw [atR]
  have hpos := p.posR
  field_simp
  unfold P16.S;linarith
end RP
end T31.Rims
