module
public import T31.NodeLift10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

-- One oriented side, first of the three cyclic orders.
structure Side10 where
  (sc U V Z w wr : Vector10)
  (uu uv uz zx σ κ : ℝ)
structure Geo10 where
  (tb tc cb cc : Vector10)
  (P Q : Pair10)
  (Dl Dh : Grid10)
  (E : ℝ)
def Side10.value (s : Side10) (g : Geo10) : Grid10 := fun i j k =>
  s.sc i + s.U i*g.tb j + s.V i*g.tc k + s.uu*g.cb j + s.uv*g.cc k - (s.uu+s.uv)
  + (s.wr i-1/16)*g.P j k - s.w i*g.Q j k
  + s.Z i*g.Dl i j k - s.uz*g.Dh i j k - s.zx*g.E

structure Side10.Valid (s : Side10) (a : Fees ℝ) (i : ℕ) (p x : ℝ) : Prop where
  S : mean1 p s.sc i ≤ a.offset + 2*a.halfW - s.σ + 2
  U0 : 0 ≤ mean1 p s.U i
  U : mean1 p s.U i ≤ a.u+s.uu
  V0 : 0 ≤ mean1 p s.V i
  V : mean1 p s.V i ≤ a.v+s.uv
  Z0 : 0 ≤ mean1 p s.Z i
  Z : mean1 p s.Z i ≤ a.z+s.uz
  w0 : 0 ≤ 2*a.halfW
  W : 2*a.halfW ≤ mean1 p s.w i
  wr0 : 0 ≤ 2*a.halfW*(x^2-s.κ)
  wr : mean1 p s.wr i ≤ 2*a.halfW*(x^2-s.κ) + 1/16
  uu : 0 ≤ s.uu
  uv : 0 ≤ s.uv
  uz : 0 ≤ s.uz
  zx : |s.Z (i+1)-s.Z i| ≤ s.zx

structure Geo10.Valid (g : Geo10) (κ : ℝ) (i j k : ℕ) (p q r x y z : ℝ) : Prop where
  y0 : 0 < y
  z0 : 0 < z
  t0 : 0 ≤ Jet.dot.v y
  t1 : 0 ≤ Jet.dot.v z
  tb : mean1 q g.tb j ≤ Jet.dot.v y
  tc : mean1 r g.tc k ≤ Jet.dot.v z
  cb : mean1 q g.cb j ≤ 1 - Jet.dot.v y
  cc : mean1 r g.cc k ≤ 1 - Jet.dot.v z
  P0 : 0 ≤ mean2 q r g.P j k
  P : mean2 q r g.P j k ≤ 1/(2*y*z)
  Q0 : 0 ≤ mean2 q r g.Q j k
  Q : 1 + (y^2+z^2-κ)/(2*y*z) ≤ mean2 q r g.Q j k
  Dl : lerp3 p q r g.Dl i j k ≤ detR x y z
  Dh : detR x y z ≤ lerp3 p q r g.Dh i j k
  E : Change10 g.Dl i j k (4*g.E)

variable {s : Side10} {g : Geo10} {a : Fees ℝ} {i j k : ℕ} {p q r x y z : ℝ}

theorem side10_interp (s : Side10) (g : Geo10) (i j k : ℕ) (p q r : ℝ) :
    lerp3 p q r (s.value g) i j k =
    mean1 p s.sc i + mean1 p s.U i*mean1 q g.tb j + mean1 p s.V i*mean1 r g.tc k
    + s.uu*mean1 q g.cb j + s.uv*mean1 r g.cc k - (s.uu+s.uv)
    + (mean1 p s.wr i-1/16)*mean2 q r g.P j k - mean1 p s.w i*mean2 q r g.Q j k
    + lerp3 p q r (fun x y z => s.Z x*g.Dl x y z) i j k
    - s.uz*lerp3 p q r g.Dh i j k - s.zx*g.E := by
  unfold Side10.value
  simp only [lerp3_add,subtract10,lerp3_mul,lerp3_const,lerp3_fst,lerp3_snd,lerp3_trd]
  simp only [lerp3,mean1,mean2,lerp]
  ring

theorem cos10 {κ w : ℝ} (hy : 0 < y) (hz : 0 < z) :
    2*w + 2*w*(x^2-κ)*(1/(2*y*z)) - 2*w*(1+(y^2+z^2-κ)/(2*y*z)) =
      -w*cosE x y z := by
  unfold cosE
  field_simp
  ring

theorem side10 (w : ℕ) (hp : p ∈ I01) (hq : q ∈ I01) (hr : r ∈ I01)
    (b : s.Valid a i p x) (t : g.Valid s.κ i j k p q r x y z) :
    lerp3 p q r (s.value g) i j k ≤ (point a x y z).cost w -
      measuredP w * (angOwn y z).v x + 2 - s.σ := by
  have U := product10 b.U0 b.U t.t0 t.tb
  have V := product10 b.V0 b.V t.t1 t.tc
  have Z := product10 b.Z0 b.Z (show 0 ≤ detR x y z from Real.sqrt_nonneg _) t.Dl
  have R := product10' t.P0 (sub_le_iff_le_add.mpr b.wr) b.wr0 t.P
  have W := mul_le_mul_of_nonneg_left t.Q b.w0 |>.trans (mul_le_mul_of_nonneg_right b.W t.Q0)
  have D := covariance10 hp hq hr b.zx t.E
  rw [side10_interp]
  dsimp only [point,TilePoint.cost]
  linarith only [U,V,Z,R,W,D,b.S,mul_le_mul_of_nonneg_left t.cb b.uu,
    mul_le_mul_of_nonneg_left t.cc b.uv,mul_le_mul_of_nonneg_left t.Dh b.uz,
    cos10 (κ:=s.κ) (x:=x) (w:=a.halfW) t.y0 t.z0]

end
end T31.Node
