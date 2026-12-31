module
public import T31.Axis16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Interval)
noncomputable section

structure Extent (A : Side) (X : Interval) : Prop where
  left : v A.r.i.l = X.a
  right : v A.r.i.h = X.b

def loss (A : Side) (p : Mark) :=
  let step := minus A.r.i.h A.r.i.l
  Nat.sub (upper (mx p.code C) (upper step step)) C

theorem err_loss {A : Side} {X : Interval} (e : Extent A X) (p : Mark) :
    X.err (v p.code)*8*sc ≤ (loss A p:ℝ) := by
  let step := minus A.r.i.h A.r.i.l
  have t := minus_hi A.r.i.h A.r.i.l
  rw [e.left,e.right] at t
  have l := sub_nonneg.mpr X.lt.le
  have w : (X.b-X.a)^2 ≤ v (upper step step) :=
    (sq_le_sq' ((neg_nonpos.mpr (l.trans t)).trans l) t).trans
      (by rw [pow_two]; exact prod_hi ..)
  have f := prod_hi (mx p.code C) (upper step step)
  rw [vx,bias,max_comm] at f
  have g := (mul_le_mul_of_nonneg_left w (le_max_left 0 (v p.code))).trans f
  have h := mul_le_mul_of_nonneg_right g pos.le
  rw [v_cast] at h
  rw [Interval.err,show ∀ x y : ℝ, x * (y / 8) * 8 = x * y by intros;ring]
  exact h.trans (cast_ge ..)

def total (a b c : ℕ) := Nat.add (above (Nat.add a (Nat.add b c)) 8) 1
theorem total_sound {X Y Z : Interval} {A B D : Side} (ex : Extent A X) (ey : Extent B Y)
    (ez : Extent D Z) (p q r : Mark) {L : ℕ}
    (h : total (loss A p) (loss B q) (loss D r) ≤ L) :
    (X.err (v p.code) + Y.err (v q.code) + Z.err (v r.code))*Face.P16.S ≤ L := by
  have f := div_hi (loss A p + (loss B q + loss D r)) (show (0:ℕ)<8 by decide)
  have g : ((above (loss A p + (loss B q + loss D r)) 8:ℕ):ℝ) ≤ L := by
    exact_mod_cast (Nat.le_succ _).trans h
  push_cast at f
  change _ * sc ≤ _
  linarith only [f,g,err_loss ex p,err_loss ey q,err_loss ez r]
end
end T31.Fix
