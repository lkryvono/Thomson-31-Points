module
public import T31.NodePrice10
@[expose] public section
namespace T31.Node
open T31.One Lane
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure SideCap10 (x : Node10.Side) (X : DigSide) : Prop where
  S : ∀ i, i<9 → X.sc i ≤ 4*2^56
  U : ∀ i, i<9 → X.U i ≤ 4*2^28
  V : ∀ i, i<9 → X.V i ≤ 4*2^28
  Z : ∀ i, i<9 → zWord x i ≤ 2*2^28
  W : ∀ i, i<9 → X.w i ≤ 2*2^28
  R : ∀ i, i<9 → X.wr i ≤ 2*2^28
  u : x.uu ≤ 2*2^28
  v : x.uv ≤ 2*2^28
  z : x.uz ≤ 2^28
  zx : x.zx ≤ 2*2^28

structure GeoCap10 (g : Node10.Geo) (G : DigGeo) : Prop where
  t0 : ∀ i, i<9 → G.t0 i ≤ 2^28
  t1 : ∀ i, i<9 → G.t1 i ≤ 2^28
  t2 : ∀ i, i<9 → G.t2 i ≤ 2^28
  c0 : ∀ i, i<9 → G.c0 i ≤ 2^28
  c1 : ∀ i, i<9 → G.c1 i ≤ 2^28
  c2 : ∀ i, i<9 → G.c2 i ≤ 2^28
  p0 : ∀ i j, i<9 → j<9 → G.p0 i j ≤ 2*2^28
  p1 : ∀ i j, i<9 → j<9 → G.p1 i j ≤ 2*2^28
  p2 : ∀ i j, i<9 → j<9 → G.p2 i j ≤ 2*2^28
  q0 : ∀ i j, i<9 → j<9 → G.q0 i j ≤ 4*2^28
  q1 : ∀ i j, i<9 → j<9 → G.q1 i j ≤ 4*2^28
  q2 : ∀ i j, i<9 → j<9 → G.q2 i j ≤ 4*2^28
  a0 : ∀ i j k, i<9 → j<9 → k<9 → G.a0 i j k ≤ 4*2^28
  a1 : ∀ i j k, i<9 → j<9 → k<9 → G.a1 i j k ≤ 4*2^28
  a2 : ∀ i j k, i<9 → j<9 → k<9 → G.a2 i j k ≤ 4*2^28
  A : ∀ i j k, i<9 → j<9 → k<9 → G.A i j k ≤ 8*2^28
  Dl : ∀ i j k, i<9 → j<9 → k<9 → G.Dl i j k ≤ 2^28
  Dh : ∀ i j k, i<9 → j<9 → k<9 → G.Dh i j k ≤ 2*2^28
  E0 : g.E0 ≤ 2^27
  E1 : g.E1 ≤ 2^27
  E2 : g.E2 ≤ 2^27

structure FCap10 (f : Node10.Face) : Prop where
  m : f.hm ≤ 4*2^28
  d0 : f.d0 ≤ 2^28
  d1 : f.d1 ≤ 2^28
  d2 : f.d2 ≤ 2^28
  goal : f.goal ≤ 16*2^56

namespace Raw10
structure Capped (b : Raw10) : Prop where
  X : SideCap10 b.x b.X
  Y : SideCap10 b.y b.Y
  Z : SideCap10 b.z b.Z
  G : GeoCap10 b.g b.G
  F : FCap10 b.f

def Under10 (u : Box10) (m : ℕ) :=
  ∀ i j k, i<9 → j<9 → k<9 → u i j k ≤ m*2^56

variable {b : Raw10}
theorem Capped.plus (h : b.Capped) : Under10 b.plus 110 := by
  intro i j k a c d
  obtain ⟨x,y,z,g,f⟩ := h
  have P := Nat.add_le_add (x.S i a) (Nat.mul_le_mul (Nat.add_le_add z.u y.v) (g.c0 i a))
  have Q := Nat.add_le_add (y.S j c) (Nat.mul_le_mul (Nat.add_le_add x.u z.v) (g.c1 j c))
  have R := Nat.add_le_add (z.S k d) (Nat.mul_le_mul (Nat.add_le_add y.u x.v) (g.c2 k d))
  have U := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add P Q)
    (Nat.mul_le_mul (x.U i a) (g.t1 j c))) (Nat.mul_le_mul (g.t0 i a) (y.V j c))
  have V := Nat.add_le_add (Nat.add_le_add R (Nat.mul_le_mul (y.U j c) (g.t2 k d)))
    (Nat.mul_le_mul (g.t1 j c) (z.V k d))
  have W := Nat.add_le_add (Nat.mul_le_mul (g.t0 i a) (z.U k d)) (Nat.mul_le_mul (x.V i a) (g.t2 k d))
  have A := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul f.m (g.A i j k a c d))
    (Nat.mul_le_mul f.d0 (g.a0 i j k a c d))) (Nat.mul_le_mul f.d1 (g.a1 i j k a c d)))
    (Nat.mul_le_mul f.d2 (g.a2 i j k a c d))
  have B := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add A (Nat.mul_le_mul (x.R i a) (g.p0 j k c d)))
      (Nat.mul_le_mul (y.R j c) (g.p1 i k a d))) (Nat.mul_le_mul (z.R k d) (g.p2 i j a c))
  have L := g.Dl i j k a c d
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add U V) W) B)
    (Nat.mul_le_mul (x.Z i a) L)) (Nat.mul_le_mul (y.Z j c) L)) (Nat.mul_le_mul (z.Z k d) L)).trans (by decide)

theorem Capped.minus (h : b.Capped) : Under10 b.minus 62 := by
  intro i j k a c d
  obtain ⟨x,y,z,g,f⟩ := h
  have P := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (x.W i a) (g.q0 j k c d))
    (Nat.mul_le_mul (y.W j c) (g.q1 i k a d))) (Nat.mul_le_mul (z.W k d) (g.q2 i j a c))
  have Q := Nat.mul_le_mul_left (2^24) (Nat.add_le_add
    (Nat.add_le_add (g.p0 j k c d) (g.p1 i k a d)) (g.p2 i j a c))
  have R := Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add x.z y.z) z.z) (g.Dh i j k a c d)
  have S := Nat.mul_le_mul_right (2^28) (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add z.u y.v) (Nat.add_le_add x.u z.v)) (Nat.add_le_add y.u x.v))
  have W := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul x.zx g.E0)
    (Nat.mul_le_mul y.zx g.E1)) (Nat.mul_le_mul z.zx g.E2)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add P Q) R)
    (Nat.add_le_add (Nat.add_le_add f.goal S) W)).trans (by decide)

theorem Capped.all (h : b.Capped) :
    Fits63 b.plus ∧ Fits63 b.minus ∧ Fits63 b.plusA ∧ Fits63 b.minusA := by
  have U : Fits63 b.plus := fun i j k a c d => (h.plus i j k a c d).trans_lt (by decide)
  have V : Fits63 b.minus := fun i j k a c d => (h.minus i j k a c d).trans_lt (by decide)
  refine ⟨U,V,?_,?_⟩
  · intro i j k a c d
    have := U i j k a c d
    unfold Raw10.plus flat10 XY10 YZ10 XZ10 at this
    unfold plusA flatA10;omega
  intro i j k a c d
  have := V i j k a c d
  unfold Raw10.minus at this
  unfold minusA;omega

end Raw10
end
end T31.Node
