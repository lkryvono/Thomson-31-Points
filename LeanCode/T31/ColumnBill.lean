module
public import T31.ColumnReal

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

structure TilePoint where
  (offset halfW u v z cosE tA tB det angle : ℝ)
def TilePoint.cost (a : TilePoint) (w : ℕ) :=
  a.offset - a.halfW*a.cosE + a.u*a.tA + a.v*a.tB + a.z*a.det + measuredP w * a.angle
structure Pin (l h : ℕ) (x : ℝ) : Prop where
  pos : 0 ≤ x
  lo : measuredP l ≤ x
  hi : x ≤ measuredP h
structure PointGeo (g : QBGrid) (i r : ℕ) (x : TilePoint) : Prop where
  ang : measuredP (read168 (Cert.branch g.g.h0 g.g.h1 g.g.h2 i) r) ≤ x.angle
  cos : x.cosE ≤ measuredP (read168 (plusAt g i) r) - measuredP (read168 (minusAt g i) r)
  left : Pin (read168 (lowA g i) r) (read168 (highA g i) r) x.tA
  right : Pin (read168 (lowB g i) r) (read168 (highB g i) r) x.tB
  height : Pin (read168 g.l r) (read168 g.h r) x.det
structure PinNode (p : ℕ) (x : TilePoint) : Prop where
  main : rdS (at56 p 0) ≤ x.offset
  lo : measuredP (at56 p 1) ≤ x.halfW
  hi : x.halfW ≤ measuredP (at56 p 2)
  u : rdS (at56 p 3) ≤ x.u
  v : rdS (at56 p 4) ≤ x.v
  z : rdS (at56 p 5) ≤ x.z

theorem upper_mul {t v : ℝ} {a l h w : ℕ} (u : Pin l h t) (b : rdS w ≤ v) :
    (a:ℝ) - scale^2*v*t ≤ signedTerm a w l h :=
  mul_shift b u.pos u.lo u.hi

theorem upper_ang {a : ℝ} {u : ℕ} (h : measuredP u ≤ a) (w : ℕ) :
    ((u*w:ℕ):ℝ) ≤ scale^2*(measuredP w*a) := by
  rw [Nat.cast_mul]
  have z : (u:ℝ) ≤ a*scale := (div_le_iff₀ scale_pos).mp h
  have t : scale * measuredP w = w := by unfold measuredP; field_simp [scale_pos.ne']
  linarith only [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg w),
    congrArg (fun r : ℝ => r*scale*a) t]

theorem upper_point {g : QBGrid} {i r p : ℕ} {x : TilePoint} (w : ℕ)
    (a : PointGeo g i r x) (b : PinNode p x) :
    (ctr:ℝ)*scale - scale^2*x.cost w +
      ↑(read168 (Cert.branch g.g.h0 g.g.h1 g.g.h2 i) r*w) ≤ (chargeAt g p i r:ℝ) := by
  let z := baseN p (read168 (plusAt g i) r) (read168 (minusAt g i) r)
  let e := signedTerm z (at56 p 3) (read168 (lowA g i) r) (read168 (highA g i) r)
  let f := signedTerm e (at56 p 4) (read168 (lowB g i) r) (read168 (highB g i) r)
  have o : (ctr:ℝ)*scale - scale^2*(x.offset-x.halfW*x.cosE) ≤ (z:ℝ) :=
    base_shift b.main b.lo b.hi a.cos
  have u : (z:ℝ)-scale^2*x.u*x.tA ≤ (e:ℝ) := upper_mul a.left b.u
  have v : (e:ℝ)-scale^2*x.v*x.tB ≤ (f:ℝ) := upper_mul a.right b.v
  have k : (f:ℝ)-scale^2*x.z*x.det ≤ (chargeAt g p i r:ℝ) := upper_mul a.height b.z
  unfold TilePoint.cost
  linarith only [o,u,v,k,upper_ang a.ang w]

end
end T31.One.Lane
