module
public import T31.SpotPrice
public import T31.FixAlpha

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set

def pl (g : QBGrid) (j r : ℕ) := read168 (plusAt g j) r
def mi (g : QBGrid) (j r : ℕ) := read168 (minusAt g j) r
def an (g : QBGrid) (j r : ℕ) := read168 (Cert.branch g.g.h0 g.g.h1 g.g.h2 j) r
def htI (g : QBGrid) (r : ℕ) := iv (read168 g.l r) (read168 g.h r)
def pinB (a : I) (l h : ℕ) :=
   Nat.ble (Nat.add big l) a.l && Nat.ble a.h (Nat.add big h)
def checkSpin (g : QBGrid) (j r : ℕ) (D : I) (a b c : SideBox) :=
   Nat.blt big (mulI b.r c.r).l &&
   Nat.ble (Nat.add (plane a b c).h (mi g j r)) (Nat.add big (pl g j r)) &&
   pinB b.t (read168 (lowA g j) r) (read168 (highA g j) r) &&
   pinB c.t (read168 (lowB g j) r) (read168 (highB g j) r) &&
   Nat.ble (an g j r) (Cert.alpha (cof a b c).h D)

structure ExactSide (a : SideBox) (r : ℝ) : Prop where
  encl : Side a r
  ran : r ∈ Icc (0.519:ℝ) 1.0623

variable {a b c : SideBox} {p q v : ℝ} {D : I} {g : QBGrid} {j r : ℕ}

theorem point_side (t : Tables) (k : ℕ) (h : meshVal t k ∈ Icc (0.519:ℝ) 1.0623) :
    ExactSide (pointAt t.mesh k) (meshVal t k) := by
  refine ⟨side_of (E.iv _ _ le_rfl le_rfl ?_),h⟩
  rw [abs_le]
  norm_num
  constructor <;> linarith [h.1,h.2]

theorem pin_of {a : I} {l h : ℕ} (u : Enc a p) (e : pinB a l h = true) : Pin l h p := by
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp e
  have t : big + l ≤ a.l := Nat.le_of_ble_eq_true b
  have v : a.h ≤ big+h := Nat.le_of_ble_eq_true c
  have x := (val_mono t).trans u.lo
  have y := u.hi.trans (val_mono v)
  rw [val_big] at x y
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) scale_pos.le) x,x,y⟩

theorem plane_bound (x : ExactSide a p) (y : ExactSide b q) (z : ExactSide c v)
    (u : big < (mulI b.r c.r).l) : cosE p q v / 2 ≤ val (plane a b c).h := by
  have m := (y.encl.len.mul z.encl.len).inv (n:=4) u (by
    norm_num
    nlinarith [y.ran.1,z.ran.1,mul_le_mul y.ran.1 z.ran.1 (by norm_num) (by linarith [y.ran.1])])
  have t := ((((y.encl.sq.add z.encl.sq).sub x.encl.sq).mul m).half).hi
  rw [cosE,div_eq_mul_inv _ (q*v)]
  exact t

theorem spin_ok (x : ExactSide a p) (y : ExactSide b q) (z : ExactSide c v)
    (h : 0 < Lane.gram p q v) (pd : big < (htI g r).l)
    (enc : Enc (htI g r) (detR p q v))
    (ok : checkSpin g j r (htI g r) a b c = true) (F : Form.Fees ℝ) :
    PointGeo g j r (spot F p q v) := by
  simp only [checkSpin,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨s,t⟩,u⟩,w⟩,k⟩ := ok
  refine ⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr k) scale_pos.le)
    (alpha_cof x.encl y.encl z.encl h pd enc),?_,pin_of y.encl.dot.toEnc u,
    pin_of z.encl.dot.toEnc w,pin_of enc (by simp [pinB,htI,iv])⟩
  apply (plane_bound x y z s).trans
  change (plane a b c).h + mi g j r ≤ big + pl g j r at t
  have e := (Nat.cast_le (α:=ℝ)).mpr t
  rw [Nat.cast_add,Nat.cast_add] at e
  change val _ ≤ measuredP (pl g j r)-measuredP (mi g j r)
  rw [val,measuredP,measuredP,← sub_div,div_le_div_iff_of_pos_right scale_pos]
  linarith

end
end T31.One.Lane.Fix
