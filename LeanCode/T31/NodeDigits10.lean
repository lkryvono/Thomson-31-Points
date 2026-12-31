module
public import T31.NodeMask10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

structure DigSide where
  (sc U V w wr : ℕ → ℕ)
structure DigGeo where
  (t0 t1 t2 c0 c1 c2 : ℕ → ℕ)
  (p0 p1 p2 q0 q1 q2 : Plane10)
  (A a0 a1 a2 Dl Dh : Box10)
def DigGeo.bias (G : DigGeo) : Box10 := fun i j k =>
  2^24 * (G.p0 j k + G.p1 i k + G.p2 i j)
structure EncSide (x : Node10.Side) (a c d e : ℕ) (X : DigSide) : Prop where
  sc : x.sc = line a X.sc
  u : x.U = line c X.U
  v : x.V = line d X.V
  w : x.w = line e X.w
  wr : x.wr = line e X.wr
structure EncGeo (g : Node10.Geo) (G : DigGeo) : Prop where
  t0 : g.t0 = line 9 G.t0
  t1 : g.t1 = line 1 G.t1
  t1s : g.t1s = line 9 G.t1
  t2 : g.t2 = line 1 G.t2
  c0 : g.c0 = line 9 G.c0
  c1 : g.c1 = line 1 G.c1
  c2 : g.c2 = line 1 G.c2
  p0 : g.p0 = plane 9 1 G.p0
  p1 : g.p1 = plane 81 1 G.p1
  p2 : g.p2 = plane 81 9 G.p2
  q0 : g.q0 = plane 9 1 G.q0
  q1 : g.q1 = plane 81 1 G.q1
  q2 : g.q2 = plane 81 9 G.q2
  A : g.A = cube G.A
  a0 : g.a0 = cube G.a0
  a1 : g.a1 = cube G.a1
  a2 : g.a2 = cube G.a2
  Dl : g.Dl = cube G.Dl
  Dh : g.Dh = cube G.Dh
  Pb : g.Pb = cube G.bias
  Dfit : BoxFit G.Dl

def XY10 (X Y : DigSide) (G : DigGeo) (a b : ℕ) : Plane10 :=
  fun i j => (X.sc i + a*G.c0 i) + (Y.sc j+b*G.c1 j) + X.U i*G.t1 j + G.t0 i*Y.V j
def XZ10 (X Z : DigSide) (G : DigGeo) : Plane10 :=
  fun i k => G.t0 i*Z.U k + X.V i*G.t2 k
def YZ10 (Y Z : DigSide) (G : DigGeo) (c : ℕ) : Plane10 :=
  fun j k => (Z.sc k+c*G.c2 k) + Y.U j*G.t2 k + G.t1 j*Z.V k
def flat10 (X Y Z : DigSide) (G : DigGeo) (a b c : ℕ) : Box10 :=
  fun i j k => XY10 X Y G a b i j + YZ10 Y Z G c j k + XZ10 X Z G i k
def flatA10 (X Y Z : DigSide) : Box10 := fun i j k => X.sc i + Y.sc j + Z.sc k

theorem ones1 : Node10.o1 = line 1 (fun _ => 1) := o1rep.trans (rep_eq (by decide) _)
theorem ones9 : Node10.o9 = line 9 (fun _ => 1) := o9rep.trans (rep_eq (by decide) _)
theorem ones81 : Node10.o81 = line 81 (fun _ => 1) := by
  unfold line;rw [← rep_eq (by decide)];decide +kernel
theorem onesIJ : Node10.oIJ = plane 81 9 (fun _ _ => 1) := by
  unfold plane
  rw [line_const (by decide),line_const (by decide)]
  decide +kernel

variable {x y z : Node10.Side} {g : Node10.Geo} {G : DigGeo} {X Y Z : DigSide} {a b c : ℕ}

end
end T31.Node
