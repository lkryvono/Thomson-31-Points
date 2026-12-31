module
public import T31.JetRegular
public import T31.JetP

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set
def mr4 (l h : ℕ) (w : J) :=
  Cert.addI (iod (divI w.x)) (mulI (iv (4*l) (4*h)) (divI w.v))
def mrR (w : Jet) (s : ℝ) := w.v s + 2*s*w.d s

theorem mr_bound {s : ℝ} {a b : ℕ} {v : J} {w : Jet}
    (h : Med v w s) (x : s ∈ Icc (measuredP a) (measuredP b))
    (p : s ∈ Icc (0.519:ℝ) 1.0623) :
    mrR w s ≤ val (mr4 a b v).h := by
  have t : E (iv (4*a) (4*b)) (4*s) 5 := by
    refine E.iv _ _ ?_ ?_ ?_
    · rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc];exact mul_le_mul_of_nonneg_left x.1 (by norm_num)
    · rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc];exact mul_le_mul_of_nonneg_left x.2 (by norm_num)
    rw [abs_le]
    norm_num
    constructor <;> linarith [p.1,p.2]
  have z := ((h.x.half.add h.x.half).add (t.mul h.v.half)).hi
  apply le_trans _ z
  exact le_of_eq (by unfold mrR;ring)

def lc (n i : ℕ) := rdS (lane n i)
structure Caps (d : Data) (dr k w : ℕ) (s : ℝ) : Prop where
  mr : mrR (model d dr k).w s ≤ lc w 0
  C : (model d dr k).C.dd s ≤ lc w 1
  A : (model d dr k).a.dd s ≤ lc w 2
  B : (model d dr k).b.dd s ≤ lc w 3
  Z : (model d dr k).z.dd s ≤ lc w 4
  R : (direct d (dr/2)).dd s ≤ lc w 5
  lo : -(model d dr k).z.v s ≤ lc w 6
  hi : (model d dr k).z.v s ≤ lc w 7
  dl : -(model d dr k).z.d s ≤ lc w 8
  dh : (model d dr k).z.d s ≤ lc w 9
  al : -(model d dr k).a.v s ≤ lc w 10
  bl : -(model d dr k).b.v s ≤ lc w 11

theorem unit_hi {p w : ℕ} {s : ℝ} (u : s ≤ val p) (e : p ≤ unb w) : s ≤ rdS w :=
   u.trans ((val_mono e).trans_eq (val_unb w))
theorem unit_lo {p w : ℕ} {s : ℝ} (u : val p ≤ s) (e : neg p ≤ unb w) : -s ≤ rdS w := by
  apply unit_hi _ e
  apply le_trans (neg_le_neg u)
  have f := sub_up (2*big) p
  rw [Nat.cast_mul,Nat.cast_ofNat] at f
  change -val p ≤ val (2*big-p)
  rw [val,val,← neg_div,div_le_div_iff_of_pos_right scale_pos]
  linarith only [f]
theorem unit_add {p w a : ℕ} {s : ℝ} (u : s ≤ measuredP a + val p)
    (e : a+p ≤ unb w) : s ≤ rdS w := by
  apply unit_hi _ e
  rw [val,Nat.cast_add,add_sub_assoc,add_div];exact u

end
end T31.One.Lane.Fix
