module
public import T31.NodeFlat10
@[expose] public section
namespace T31.Node
open T31.One Lane
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Raw10 where
  (f : Node10.Face)
  (g : Node10.Geo)
  (x y z : Node10.Side)
  (G : DigGeo)
  (X Y Z : DigSide)
namespace Raw10
variable (b : Raw10)
structure Enc : Prop where
  x : EncSide b.x 9 9 9 81 b.X
  y : EncSide b.y 1 9 1 9 b.Y
  z : EncSide b.z 1 1 1 1 b.Z
  g : EncGeo b.g b.G

def M0 := b.z.uu + b.y.uv
def M1 := b.x.uu + b.z.uv
def M2 := b.y.uu + b.x.uv
def step := b.x.zx*b.g.E0 + b.y.zx*b.g.E1 + b.z.zx*b.g.E2
def rest : Box10 := fun i j k =>
  b.f.hm*b.G.A i j k + b.f.d0*b.G.a0 i j k + b.f.d1*b.G.a1 i j k + b.f.d2*b.G.a2 i j k +
  b.X.wr i*b.G.p0 j k + b.Y.wr j*b.G.p1 i k + b.Z.wr k*b.G.p2 i j
def cosq : Box10 := fun i j k =>
  b.X.w i*b.G.q0 j k + b.Y.w j*b.G.q1 i k + b.Z.w k*b.G.q2 i j
def plus : Box10 := fun i j k =>
  flat10 b.X b.Y b.Z b.G b.M0 b.M1 b.M2 i j k + b.rest i j k +
    zWord b.x i*b.G.Dl i j k + zWord b.y j*b.G.Dl i j k + zWord b.z k*b.G.Dl i j k
def minus : Box10 := fun i j k =>
  b.cosq i j k + b.G.bias i j k + (b.x.uz+b.y.uz+b.z.uz)*b.G.Dh i j k +
    (b.f.goal+(b.M0+b.M1+b.M2)*2^28+b.step)
def plusA : Box10 := fun i j k => flatA10 b.X b.Y b.Z i j k + b.rest i j k
def minusA : Box10 := fun i j k => b.cosq i j k + b.G.bias i j k + b.f.goal

def Fits63 (v : Box10) := ∀ i j k, i<9 → j<9 → k<9 → v i j k < 2^63

theorem rest_ok (p : b.Enc) :
    Node10.rest b.f b.g b.x b.y b.z = cube b.rest := by
  change b.f.hm*b.g.A + b.f.d0*b.g.a0 + b.f.d1*b.g.a1 + b.f.d2*b.g.a2 +
    b.x.wr*b.g.p0 + b.y.wr*b.g.p1 + b.z.wr*b.g.p2 = _
  rw [p.g.A,p.g.a0,p.g.a1,p.g.a2,p.x.wr,p.y.wr,p.z.wr,p.g.p0,p.g.p1,p.g.p2,takeX,takeY,takeZ]
  simp only [cube_scale,cube_add];rfl

theorem cosq_ok (p : b.Enc) :
    Node10.cosq b.g b.x b.y b.z = cube b.cosq := by
  change b.x.w*b.g.q0 + b.y.w*b.g.q1 + b.z.w*b.g.q2 = _
  rw [p.x.w,p.y.w,p.z.w,p.g.q0,p.g.q1,p.g.q2,takeX,takeY,takeZ,cube_add,cube_add];rfl

def delta (P Q : Box10) : Box10 := fun i j k => 2^63+P i j k-Q i j k
theorem no_borrow {P Q : Box10} (small : Fits63 Q) :
    cube (fun _ _ _ => 2^63)+cube P-cube Q = cube (delta P Q) := by
  rw [cube_add];exact cube_sub (fun i j k u v w => (small i j k u v w).le.trans (Nat.le_add_right ..))

theorem cash_delta {P Q : Box10} (h : Fits63 P) {i j k : ℕ} (a : i<9) (c : j<9) (d : k<9) :
    balance10 (cube (delta P Q)) i j k =
    fp56 (P i j k) - fp56 (Q i j k) ∨ 2^63+P i j k < Q i j k := by
  have fit : BoxFit (delta P Q) := by
    intro i j k u v w;have := h i j k u v w;unfold delta;omega
  by_cases t : Q i j k ≤ 2^63+P i j k
  · left;unfold balance10 cash9 fp56
    rw [cube_at fit a c d,delta,Nat.cast_sub t,Nat.cast_add]
    push_cast;ring
  right;omega

end Raw10
end
end T31.Node
