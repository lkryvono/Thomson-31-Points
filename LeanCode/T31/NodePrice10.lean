module
public import T31.NodeSlack10
@[expose] public section
namespace T31.Node
open T31.One Lane
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Shifts10 where
  (s0 s1 s2 k0 k1 k2 : ℝ)

def DigSide.read (X : DigSide) (x : Node10.Side) (σ κ : ℝ) : Side10 :=
  ⟨fp56 ∘ X.sc,fp28 ∘ X.U,fp28 ∘ X.V,fp28 ∘ zWord x,fp28 ∘ X.w,fp28 ∘ X.wr,
   fp28 x.uu,fp28 x.uv,fp28 x.uz,fp28 x.zx,σ,κ⟩
def DigSide.readA (X : DigSide) (σ κ : ℝ) : Side10 :=
  ⟨fp56 ∘ X.sc,fun _ => 0,fun _ => 0,fun _ => 0,fp28 ∘ X.w,fp28 ∘ X.wr,
   0,0,0,0,σ,κ⟩

namespace DigGeo
variable (G : DigGeo)
def first (g : Node10.Geo) : Geo10 :=
  ⟨fp28 ∘ G.t1,fp28 ∘ G.t2,fp28 ∘ G.c1,fp28 ∘ G.c2,
    fun j k => fp28 (G.p0 j k),fun j k => fp28 (G.q0 j k),
    fun i j k => fp28 (G.Dl i j k),fun i j k => fp28 (G.Dh i j k),fp28 g.E0⟩
def second (g : Node10.Geo) : Geo10 :=
  ⟨fp28 ∘ G.t2,fp28 ∘ G.t0,fp28 ∘ G.c2,fp28 ∘ G.c0,
    fun k i => fp28 (G.p1 i k),fun k i => fp28 (G.q1 i k),
    fun j k i => fp28 (G.Dl i j k),fun j k i => fp28 (G.Dh i j k),fp28 g.E1⟩
def third (g : Node10.Geo) : Geo10 :=
  ⟨fp28 ∘ G.t0,fp28 ∘ G.t1,fp28 ∘ G.c0,fp28 ∘ G.c1,
    fun i j => fp28 (G.p2 i j),fun i j => fp28 (G.q2 i j),
    fun k i j => fp28 (G.Dl i j k),fun k i j => fp28 (G.Dh i j k),fp28 g.E2⟩
def angles : Angle10 :=
  ⟨fun i j k => fp28 (G.A i j k),fun i j k => fp28 (G.a0 i j k),
   fun i j k => fp28 (G.a1 i j k),fun i j k => fp28 (G.a2 i j k)⟩
end DigGeo

namespace Raw10
variable (b : Raw10) (s : Shifts10)
def trio : Trio10 :=
  ⟨b.X.read b.x s.s0 s.k0,b.Y.read b.y s.s1 s.k1,b.Z.read b.z s.s2 s.k2,
    b.G.first b.g,b.G.second b.g,b.G.third b.g,rate10 b.f,b.G.angles⟩
def trioA : Trio10 :=
  ⟨b.X.readA s.s0 s.k0,b.Y.readA s.s1 s.k1,b.Z.readA s.s2 s.k2,
    b.G.first b.g,b.G.second b.g,b.G.third b.g,rate10 b.f,b.G.angles⟩

theorem net (i j k : ℕ) :
    fp56 b.f.goal + (fp56 (b.plus i j k) - fp56 (b.minus i j k)) = (b.trio s).value i j k := by
  simp only [fp56,plus,minus,flat10,XY10,YZ10,XZ10,cosq,rest,step,M0,M1,M2,DigGeo.bias,
    trio,Trio10.value,Rate10.value,Side10.value,DigSide.read,DigGeo.first,DigGeo.second,
    DigGeo.third,DigGeo.angles,rate10,Function.comp_apply,fp28,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem netA (i j k : ℕ) :
    fp56 b.f.goal + (fp56 (b.plusA i j k) - fp56 (b.minusA i j k)) = (b.trioA s).value i j k := by
  simp only [fp56,plusA,minusA,flatA10,cosq,rest,DigGeo.bias,
    trioA,Trio10.value,Rate10.value,Side10.value,DigSide.readA,DigGeo.first,DigGeo.second,
    DigGeo.third,DigGeo.angles,rate10,Function.comp_apply,fp28,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem lane10 (p : b.Enc) (q : Fits63 b.plus) (r : Fits63 b.minus) :
    LaneOK10 (b.trio s) (Node10.slack b.f b.g b.x b.y b.z) b.f := by
  intro i j k u v w
  rw [b.slack_ok p q r,(cash_delta (Q:=b.minus) q u v w).resolve_right
    (not_lt.mpr ((r i j k u v w).le.trans (Nat.le_add_right ..)))]
  exact (b.net s i j k).le

theorem lane10A (p : b.Enc) (q : Fits63 b.plusA) (r : Fits63 b.minusA) :
    LaneOK10 (b.trioA s) (Node10.slackA b.f b.g b.x b.y b.z) b.f := by
  intro i j k u v w
  rw [b.slackA_ok p q r,(cash_delta (Q:=b.minusA) q u v w).resolve_right
    (not_lt.mpr ((r i j k u v w).le.trans (Nat.le_add_right ..)))]
  exact (b.netA s i j k).le

end Raw10
end
end T31.Node
