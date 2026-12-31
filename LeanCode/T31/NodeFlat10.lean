module
public import T31.NodeDigits10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

variable {x y z : Node10.Side} {g : Node10.Geo} {G : DigGeo} {X Y Z : DigSide} {a b c : ℕ}

theorem flat10_ok (p : EncSide x 9 9 9 81 X) (q : EncSide y 1 9 1 9 Y) (r : EncSide z 1 1 1 1 Z)
    (s : EncGeo g G) (l : Small10 (XY10 X Y G a b)) (m : Small10 (XZ10 X Z G)) (c : ℕ) :
    Node10.flat g x y z a b c = cube (flat10 X Y Z G a b c) := by
  have P : (x.sc+a*g.c0)*Node10.o1 + (y.sc+b*g.c1)*Node10.o9 + x.U*g.t1 + y.V*g.t0 =
      plane 9 1 (XY10 X Y G a b) := by
    rw [mul_comm (y.sc+b*g.c1),mul_comm y.V,p.sc,q.sc,p.u,q.v,s.c0,s.c1,s.t1,s.t0,ones1,ones9]
    rw [line_scale _ _ a,line_scale _ _ b,line_add,line_add,cross10,cross10,cross10,cross10,plane_add,plane_add,plane_add]
    simp only [one_mul,mul_one]
    rfl
  have Q : (z.sc+c*g.c2)*Node10.o9 + y.U*g.t2 + z.V*g.t1s = plane 9 1 (YZ10 Y Z G c) := by
    rw [mul_comm (z.sc+c*g.c2),mul_comm z.V,r.sc,q.u,r.v,s.c2,s.t2,s.t1s,ones9]
    rw [line_scale _ _ c,line_add,cross10,cross10,cross10,plane_add,plane_add]
    simp only [one_mul]
    rfl
  have R : z.U*g.t0+x.V*g.t2 = plane 9 1 (XZ10 X Z G) := by
    rw [mul_comm z.U,r.u,p.v,s.t0,s.t2,cross10,cross10,plane_add];rfl
  change Node10.lift ((x.sc+a*g.c0)*Node10.o1 + (y.sc+b*g.c1)*Node10.o9 + x.U*g.t1 + y.V*g.t0)
    *Node10.o1 + ((z.sc+c*g.c2)*Node10.o9+y.U*g.t2+z.V*g.t1s)*Node10.o81 +
    (((z.U*g.t0+x.V*g.t2)*Node10.k1) &&& Node10.m1)*Node10.o9 = _
  rw [P,Q,R,lift10 l,one_lift10 m,mul_comm _ Node10.o1,mul_comm _ Node10.o81,
    mul_comm _ Node10.o9,ones1,ones81,ones9,takeZ,takeX,takeY,cube_add,cube_add]
  simp only [one_mul];rfl

theorem flatA10_ok (p : EncSide x 9 9 9 81 X) (q : EncSide y 1 9 1 9 Y) (r : EncSide z 1 1 1 1 Z)
    (l : Small10 (fun i j => X.sc i + Y.sc j)) :
    Node10.flatA x y z = cube (flatA10 X Y Z) := by
  have A : x.sc*Node10.o1+y.sc*Node10.o9 = plane 9 1 (fun i j => X.sc i + Y.sc j) := by
    rw [mul_comm y.sc,p.sc,q.sc,ones1,ones9,cross10,cross10,plane_add]
    simp only [one_mul,mul_one]
  change Node10.lift (x.sc*Node10.o1+y.sc*Node10.o9)*Node10.o1+z.sc*Node10.oIJ = _
  rw [A,lift10 l,mul_comm _ Node10.o1,ones1,r.sc,onesIJ,takeZ,takeZ,cube_add]
  simp only [one_mul,mul_one];rfl

end
end T31.Node
