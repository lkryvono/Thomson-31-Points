module
public import T31.Width13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix.G13
open Speed
open Face (Interval Jet Branch Δ Δ_rot)
open Face.Chord
noncomputable section

def denom (l u : ℕ) := input ⟨C+l,C+(u+1)⟩
def overBox (X Y Z : Interval) (G D : J) :=
  ∀ r ∈ X.pts, ∀ s ∈ Y.pts, ∀ t ∈ Z.pts,
    let g := Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)
    0 < g ∧ Mem G g ∧ Mem D (Real.sqrt g)
def curve (x y z : ℕ) (G D : J) (W : ℕ) : Mark :=
  (alg x y z (box x) (box y) (box z)).add (weighted (box x) (box y) (box z) G D W)

variable {i j k : Branch} {x y z d u W : ℕ} {a b c : ℝ} {X Y Z : Interval} {G D : J}
theorem overBox.rot (h : overBox X Y Z G D) : overBox Y Z X G D := by
  intro r hr s hs t ht
  dsimp only
  rw [Δ_rot]
  exact h t ht r hr s hs

theorem overBox_of (l : Track x i X a) (m : Track y j Y b) (n : Track z k Z c)
    (e : (grams (box x) (box y) (box z)).ok = true)
    (q : roots (grams (box x) (box y) (box z)).i d u = true) :
    overBox X Y Z (grams (box x) (box y) (box z)) (denom d u) := by
  intro r hr s hs t ht
  have g := (l.data r hr).good.grams (m.data s hs).good (n.data t ht).good
  obtain ⟨p,h,o⟩ := roots_sound g e q
  refine ⟨p,g,fun _ => ?_⟩
  rw [← v_add d] at h
  rw [← v_add (u+1)] at o
  exact ⟨h,o⟩

theorem pure_of (l : Track x i X a) (m : Track y j Y b) (n : Track z k Z c)
    (w : Shift i j k W) (h : overBox X Y Z G D) (p : (curve x y z G D W).ok = true) :
    Branch.Pure i j k X Y Z (v (curve x y z G D W).code) := by
  intro r hr s hs t ht
  have e := l.data r hr
  have f := m.data s hs
  have g := n.data t ht
  obtain ⟨pr,hz⟩ := l.valid r hr
  obtain ⟨ps,hy⟩ := m.valid s hs
  obtain ⟨pt,hx⟩ := n.valid t ht
  obtain ⟨pg,kd,md⟩ := h r hr s hs t ht
  refine ⟨l.smooth r hr,pr.ne',hz,hy,hx,pg,?_⟩
  change (Branch.algebra i j k s t).dd r + (Branch.angular i j k (Jet.dot.v s) (Jet.dot.v t)).dd r ≤ _
  rw [Branch.algebra_dd _ _ _ pr.ne' ps.ne' pt.ne']
  have val := weighted_hi e.good f.good g.good w pr hz pg kd md
  exact ((e.alg f g ps pt).add val) p

def total (x y z : ℕ) (G D : J) (W : ℕ) :=
  loss x (curve x y z G D W) + (loss y (curve y z x G D W) + loss z (curve z x y G D W))

theorem local_of (l : Track x i X a) (m : Track y j Y b) (n : Track z k Z c)
    (s : Shift i j k W) (h : overBox X Y Z G D)
    (p : (curve x y z G D W).ok = true) (q : (curve y z x G D W).ok = true)
    (r : (curve z x y G D W).ok = true) :
    Face.P13.Local i j k X Y Z (w (total x y z G D W)) := by
  refine ⟨_,_,_,pure_of l m n s h p,pure_of m n l s.rot h.rot q,
    pure_of n l m s.rot.rot h.rot.rot r,?_⟩
  rw [add_assoc]
  have add (a b : ℕ) : w (a+b) = w a + w b := by rw [w,w,w,Nat.cast_add,add_div]
  rw [total,add,add]
  exact add_le_add (l.err _) (add_le_add (m.err _) (n.err _))
end
end T31.Fix.G13
