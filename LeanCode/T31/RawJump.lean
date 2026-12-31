module
public import T31.RawPaid

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
structure Jumps (P Q : Fees Jet) (s : ℝ) (w : ℕ) : Prop where
  B : Q.offset.d s - P.offset.d s ≤ fld w 0
  l : fld w 1 ≤ 2*(P.halfW.d s-Q.halfW.d s)
  h : 2*(P.halfW.d s-Q.halfW.d s) ≤ fld w 2
  a : Q.u.d s - P.u.d s ≤ fld w 3
  b : Q.v.d s - P.v.d s ≤ fld w 4
  z : Q.z.d s - P.z.d s ≤ fld w 5

structure Kink (f : Row) (k : ℕ) (s u v t : ℝ) : Prop where
  b : Encl f k t
  h : Encl f (k+2) (t*max (cosE s u v/2) 0)
  l : Encl f (k+4) (t*min (cosE s u v/2) 0)
  u0 : Encl f (k+6) (t*Jet.dot.v u)
  v0 : Encl f (k+8) (t*Jet.dot.v v)
  d : Encl f (k+10) (t*detR s u v)
variable {s u v t : ℝ} {w k : ℕ} {P Q : Fees Jet} {f : Row}
theorem Encl.down {a b : ℝ} (u : Encl f k a) (w : ℕ) (p : a≤0) (e : rdS w ≤ b) :
    IsCost (pmul f k w U) (diff w U) (b*a) :=
  le_trans (mul_le_mul_of_nonpos_right e p) (u.uprod w)

theorem Kink.charge (e : Kink f k s u v t) (p : 0≤t)
    (hu : 0≤Jet.dot.v u) (hv : 0≤Jet.dot.v v) (a : Jumps P Q s w) :
    AtFee (preJump 1 f k w) 1 (t*changeRate P Q s u v) := by
  have B := e.b.raise _ p a.B
  have L := e.l.down _ (mul_nonpos_of_nonneg_of_nonpos p (min_le_right ..)) a.l
  have H := e.h.raise _ (mul_nonneg p (le_max_right ..)) a.h
  have U0 := e.u0.raise _ (mul_nonneg p hu) a.a
  have V := e.v0.raise _ (mul_nonneg p hv) a.b
  have D := e.d.raise _ (mul_nonneg p (Real.sqrt_nonneg _)) a.z
  have E := (((((B.add H).add L).add U0).add V).add D).done
  rw [show diff (at56 w 0) U + diff (at56 w 2) U + diff (at56 w 1) U = diff (at56 w 0) U + diff (at56 w 1) U + diff (at56 w 2) U from by omega] at E
  apply AtFee.mono E
  have c := max_add_min (cosE s u v/2) 0
  rw [add_zero] at c
  rw [show max (cosE s u v/2) 0 = _ from eq_sub_of_add_eq c]
  unfold changeRate
  exact le_of_eq (by ring)
theorem Kink.jump (e : Kink f k s u v t) (p : 0≤t)
    (hu : 0≤Jet.dot.v u) (hv : 0≤Jet.dot.v v) (a : Jumps P Q s w) :
    t*max 0 (changeRate P Q s u v) ≤ jumpR (jumpN f k w) := by
  have b := e.charge p hu hv a
  rw [mul_max_of_nonneg _ _ p,mul_zero]
  apply max_le (div_nonneg (Nat.cast_nonneg _) (by positivity))
  apply le_trans b
  unfold feeR jumpN
  rw [Nat.cast_one,one_mul]
  exact div_le_div_of_nonneg_right ((sub_le_sub (Nat.cast_le.mpr (le_max_left ..)) le_rfl).trans
    (sub_up ..)) (by positivity)

end
end T31.One.Lane.Fix
