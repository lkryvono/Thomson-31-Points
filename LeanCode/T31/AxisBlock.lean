module
public import T31.AggReady

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def axisN (f : Row) (m x y z : ℕ) (a b c : Slots) :=
  a.self + max (b.pl+c.nl) (b.ph+c.nh) +
  max (anglesK 1 f m x y z 13) (anglesK 1 f m x y z 20) +
  max (a.zl+b.jl+c.kl) (a.zh+b.jh+c.kh)

variable {n : ℕ} {a b c : Slots} {p q r : Tests} {A B C : Matrix} {f : Row} {m x y z : ℕ}

theorem axis_pack (u : Columns n f) (s : m<2^56) (t : x<2^56) (v : y<2^56) (w : z<2^56)
    (a' : Stack n a p A) (b' : Stack n b q B) (c' : Stack n c r C) :
    Bound n (axis4 (rep 128 n) f m x y z a b c) (20*bulk)
      (fun i => axisN (Slice f i) m x y z (A i) (B i) (C i)) := by
  have P := (b'.pl.bound.add c'.nl.bound).max (b'.ph.bound.add c'.nh.bound) (by decide)
  have D := (angle_pack u s t v w (by decide : 13<395)).max
    (angle_pack u s t v w (by decide : 20<395)) (by decide)
  have Q := ((a'.zl.bound.add b'.jl.bound).add c'.kl.bound).max
    ((a'.zh.bound.add b'.jh.bound).add c'.kh.bound) (by decide)
  exact (((a'.self.bound.add P).add D).add Q).widen (by decide)

theorem used_bit (i : ℕ) (hi : i<n) (t : Stack n a p A)
    (onbit : a.used.testBit (128*i) = true) : p i = true := by
  have y := get_bit 128 a.used i 0
  rw [add_zero,onbit,decide_eq_true (by decide : 0<128),Bool.true_and,t.used,flag_get _ hi] at y
  cases h : p i
  · simp [flag,h] at y
  rfl

theorem jump3 {len : ℕ} (a : Columns n f) {g h : Row} (b : Columns n g) (c : Columns n h)
    (s : len≤31) (ep : EP) :
    Bound n (sum4 (rep 128 n) f ep 0 len + sum4 (rep 128 n) g ep 1 len +
        sum4 (rep 128 n) h ep 2 len) (90*bulk)
      (fun i => jumpsN (Slice f i) ep 0 len + jumpsN (Slice g i) ep 1 len + jumpsN (Slice h i) ep 2 len) :=
  (((agg_jump a s ep 0).add (agg_jump b s ep 1)).add (agg_jump c s ep 2)).widen (by decide)

end
end T31.One.Lane.Block
