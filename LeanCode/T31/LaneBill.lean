module
public import T31.LaneSurface

@[expose] public section

/-! One moving chord. The second and third sides retain all five
coefficients. The angle weights remain fixed across the whole box. -/
namespace T31.One.Lane.Form
open T31.Face
noncomputable section
set_option maxHeartbeats 850000

structure Fees (α : Type) where
  (offset halfW u v z : α)

def sample (a : Fees Jet) (r : ℝ) : Fees ℝ :=
  ⟨a.offset.v r,a.halfW.v r,a.u.v r,a.v.v r,a.z.v r⟩
def point (a : Fees ℝ) (r u v : ℝ) : TilePoint :=
  ⟨a.offset,a.halfW,a.u,a.v,a.z,cosE r u v,Jet.dot.v u,Jet.dot.v v,detR r u v,(angOwn u v).v r⟩
def bill (a b c : Fees ℝ) (i j k : ℕ) (r u v : ℝ) :=
  (point a r u v).cost i + (point b u v r).cost j + (point c v r u).cost k

def mainJ (a : Fees Jet) (u v : ℝ) : Jet :=
  (((a.offset.add (Jet.scale (-1) (a.halfW.mul (cosOwn u v)))).add
    (Jet.scale (Jet.dot.v u) a.u)).add (Jet.scale (Jet.dot.v v) a.v)).add (a.z.mul (detJet u v))
def sideJ (b c : Fees ℝ) (u v : ℝ) : Jet :=
  ((((Jet.constant (b.offset+c.offset+b.u*Jet.dot.v v+c.v*Jet.dot.v u)).add
    (Jet.scale (b.v+c.u) Jet.dot)).add (Jet.scale (-b.halfW) (cosOff u v))).add
    (Jet.scale (-c.halfW) (cosOff v u))).add (Jet.scale (b.z+c.z) (detJet u v))
def angleJ (x y z u v : ℝ) : Jet :=
  ((Jet.scale x (angOwn u v)).add (Jet.scale y (angOff u v))).add (Jet.scale z (angOff v u))
def combined (a : Fees Jet) (b c : Fees ℝ) (i j k : ℕ) (u v : ℝ) : Jet :=
  ((mainJ a u v).add (sideJ b c u v)).add (angleJ (measuredP i) (measuredP j) (measuredP k) u v)

theorem det_cycle (r u v : ℝ) : detR r u v = detR u v r := by
  unfold detR gram Δ
  congr 1
  ring

theorem combined_value (a : Fees Jet) (b c : Fees ℝ) (i j k : ℕ) (r u v : ℝ) :
    (combined a b c i j k u v).v r = bill (sample a r) b c i j k r u v := by
  simp only [combined,mainJ,sideJ,angleJ,bill,point,TilePoint.cost,sample,Jet.add,Jet.mul,
    Jet.scale,Jet.constant,cosOwn,cosOff,detJet,angOwn,angOff,Jet.comp,Jet.own,Jet.off]
  rw [← det_cycle r u v,det_cycle v r u,cosE_swap u v r,
    angle_swap (Jet.dot.v u) (Jet.dot.v r) (Jet.dot.v v)]
  ring

def Regular (a : Fees Jet) (r : ℝ) :=
  a.offset.At r ∧ a.halfW.At r ∧ a.u.At r ∧ a.v.At r ∧ a.z.At r
structure Triangle (r u v : ℝ) : Prop where
  start : 0 < r
  stop : r < 2
  left : 0 < u
  right : 0 < v
  mid : (Jet.dot.v r)^2 < 1
  lo : (Jet.dot.v u)^2 < 1
  hi : (Jet.dot.v v)^2 < 1
  det : 0 < gram r u v

theorem combined_at {a : Fees Jet} (b c : Fees ℝ) (i j k : ℕ) {r u v : ℝ}
    (h : Regular a r) (s : Triangle r u v) : (combined a b c i j k u v).At r := by
  obtain ⟨o,w,x,y,z⟩ := h
  have t := detJet_at s.det
  have f : 0 < gram u r v := by
    rw [show gram u r v = gram r u v by unfold gram Δ; ring];exact s.det
  have g : 0 < gram v r u := by
    rw [show gram v r u = gram r u v by unfold gram Δ; ring];exact s.det
  have m : (mainJ a u v).At r :=
    (((o.add ((w.mul (cosOwn_at r u v)).scale (-1))).add (x.scale _)).add (y.scale _)).add (z.mul t)
  have n : (sideJ b c u v).At r :=
    (((((Jet.constant_at _ _).add ((Jet.dot_at r).scale _)).add
       ((cosOff_at u s.start s.right).scale _))).add
       ((cosOff_at v s.start s.left).scale _)).add (t.scale _)
  exact (m.add n).add ((((angOwn_at s.lo s.hi s.det).scale _).add
    ((angOff_at s.mid s.hi f).scale _)).add ((angOff_at s.mid s.lo g).scale _))
end
end T31.One.Lane.Form

-- The local theorem audit includes private lemmas.
