module
public import T31.NodeRaw10
@[expose] public section
namespace T31.Node
open T31.One Lane
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Raw10
variable (b : Raw10)
def i9 := Node10.nine b.g.Dl Node10.mi0 Node10.mi1 Node10.mi2 Node10.mi3 Node10.mi4 Node10.mi5 Node10.mi6 Node10.mi7 Node10.mi8 b.x
def j9 := Node10.nine b.g.Dl Node10.mj0 Node10.mj1 Node10.mj2 Node10.mj3 Node10.mj4 Node10.mj5 Node10.mj6 Node10.mj7 Node10.mj8 b.y
def k9 := Node10.nine b.g.Dl Node10.mk0 Node10.mk1 Node10.mk2 Node10.mk3 Node10.mk4 Node10.mk5 Node10.mk6 Node10.mk7 Node10.mk8 b.z
theorem left_ok (p : b.Enc) (q : Fits63 b.plus) : Node10.h729 + Node10.flat b.g b.x b.y b.z b.M0 b.M1 b.M2 +
      Node10.rest b.f b.g b.x b.y b.z + b.i9+b.j9+b.k9 =
      cube (fun _ _ _ => 2^63) + cube b.plus := by
  have P : Small10 (XY10 b.X b.Y b.G b.M0 b.M1) := by
    intro i u j v
    have := q i j 0 u v (by decide)
    unfold plus flat10 at this;omega
  have Q : Small10 (XZ10 b.X b.Z b.G) := by
    intro i u k v
    have := q i 0 k u (by decide) v
    unfold plus flat10 at this;omega
  have HI : b.i9 = cube (fun i j k => zWord b.x i * b.G.Dl i j k) := by
    unfold i9;rw [p.g.Dl];exact nineI _ p.g.Dfit
  have HJ : b.j9 = cube (fun i j k => zWord b.y j * b.G.Dl i j k) := by
    unfold j9;rw [p.g.Dl];exact nineJ _ p.g.Dfit
  have HK : b.k9 = cube (fun i j k => zWord b.z k * b.G.Dl i j k) := by
    unfold k9;rw [p.g.Dl];exact nineK _ p.g.Dfit
  rw [HI,HJ,HK,half_cube,flat10_ok p.x p.y p.z p.g P Q,b.rest_ok p]
  simp only [add_assoc]
  apply congrArg (fun u : ℕ => cube (fun _ _ _ => 2^63)+u)
  simp only [cube_add]
  apply cube_congr;intro i j k _ _ _
  simp only [plus,add_assoc]
theorem right_ok (p : b.Enc) : Node10.cosq b.g b.x b.y b.z + b.g.Pb + (b.x.uz+b.y.uz+b.z.uz)*b.g.Dh +
    (b.f.goal + ((b.M0+b.M1+b.M2) <<< 28) + b.x.zx*b.g.E0 + b.y.zx*b.g.E1 + b.z.zx*b.g.E2)*Node10.o729 =
      cube b.minus := by
    rw [b.cosq_ok p,p.g.Pb,p.g.Dh,Nat.shiftLeft_eq,cube_scale,cube_const]
    simp only [cube_add]
    apply cube_congr;intro i j k _ _ _
    simp only [minus,step,add_assoc]
open Node10
section
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:60 " =' " => Nat.beq
local infixl:63 " &' " => Nat.land
local infixl:63 " |' " => Nat.lor
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:75 " >>' " => Nat.shiftRight

theorem separate3 (a b c : ℕ) (u : ℕ → ℕ → ℕ → ℕ) :
    Node10.force a (fun i => Node10.force b fun j => Node10.force c fun k => u i j k) =
      u a b c := rfl
def rawF (f : Face) (g : Geo) (x y z : Side) (M0 M1 M2 : ℕ) :=
  (h729 +' flat g x y z M0 M1 M2 +' Node10.rest f g x y z +'
    nine g.Dl mi0 mi1 mi2 mi3 mi4 mi5 mi6 mi7 mi8 x +' nine g.Dl mj0 mj1 mj2 mj3 mj4 mj5 mj6 mj7 mj8 y +' nine g.Dl mk0 mk1 mk2 mk3 mk4 mk5 mk6 mk7 mk8 z) -'
  (Node10.cosq g x y z +' g.Pb +' (x.uz +' y.uz +' z.uz) *' g.Dh +' (f.goal +' ((M0 +' M1 +' M2) <<' 28) +' x.zx *' g.E0 +' y.zx *' g.E1 +' z.zx *' g.E2) *' o729)

theorem separate (f : Face) (g : Geo) (x y z : Side) :
    slack f g x y z =
    rawF f g x y z (z.uu +' y.uv) (x.uu +' z.uv) (y.uu +' x.uv) := by
  exact separate3 (z.uu +' y.uv) (x.uu +' z.uv) (y.uu +' x.uv) (fun M0 M1 M2 =>
  (h729 +' flat g x y z M0 M1 M2 +' Node10.rest f g x y z +'
    nine g.Dl mi0 mi1 mi2 mi3 mi4 mi5 mi6 mi7 mi8 x +' nine g.Dl mj0 mj1 mj2 mj3 mj4 mj5 mj6 mj7 mj8 y +' nine g.Dl mk0 mk1 mk2 mk3 mk4 mk5 mk6 mk7 mk8 z) -'
  (Node10.cosq g x y z +' g.Pb +' (x.uz +' y.uz +' z.uz) *' g.Dh +' (f.goal +' ((M0 +' M1 +' M2) <<' 28) +' x.zx *' g.E0 +' y.zx *' g.E1 +' z.zx *' g.E2) *' o729)
)
end
theorem raw_expanded : Node10.slack b.f b.g b.x b.y b.z = (Node10.h729 + Node10.flat b.g b.x b.y b.z b.M0 b.M1 b.M2 +
      Node10.rest b.f b.g b.x b.y b.z + b.i9+b.j9+b.k9) - (Node10.cosq b.g b.x b.y b.z + b.g.Pb + (b.x.uz+b.y.uz+b.z.uz)*b.g.Dh +
    (b.f.goal + ((b.M0+b.M1+b.M2) <<< 28) + b.x.zx*b.g.E0 + b.y.zx*b.g.E1 + b.z.zx*b.g.E2)*Node10.o729) := by
  rw [separate]
  apply congrArg₂ Nat.sub
  · rfl
  rfl

theorem slack_ok (p : b.Enc) (q : Fits63 b.plus) (r : Fits63 b.minus) :
    Node10.slack b.f b.g b.x b.y b.z = cube (delta b.plus b.minus) := by
  rw [b.raw_expanded]
  exact (congrArg₂ Nat.sub (b.left_ok p q) (b.right_ok p)).trans (no_borrow r)

theorem slackA_ok (p : b.Enc) (q : Fits63 b.plusA) (r : Fits63 b.minusA) :
    Node10.slackA b.f b.g b.x b.y b.z = cube (delta b.plusA b.minusA) := by
  have l : Small10 (fun i j => b.X.sc i + b.Y.sc j) := by
    intro i hi j hj
    have := q i j 0 hi hj (by decide)
    exact lt_of_le_of_lt (Nat.le_add_right ..) (lt_of_le_of_lt (Nat.le_add_right ..) this)
  change Node10.h729 + Node10.flatA b.x b.y b.z + Node10.rest b.f b.g b.x b.y b.z -
    (Node10.cosq b.g b.x b.y b.z + b.g.Pb + b.f.goal*Node10.o729) = _
  rw [half_cube,flatA10_ok p.x p.y p.z l,b.rest_ok p,b.cosq_ok p,p.g.Pb,cube_const,add_assoc,
    cube_add _ (b.rest),cube_add b.cosq,cube_add _ (fun _ _ _ => b.f.goal)]
  exact no_borrow r

end Raw10
end
end T31.Node
