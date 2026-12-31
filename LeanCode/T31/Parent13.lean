module
public import T31.Permute13

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Sorted
open Speed Fix Fix.G13
open Face (Interval Jet Branch Δ)
noncomputable section

def wider (x m : ℕ) :=
  Nat.ble (at64 m 4) (at64 x 4) && Nat.ble (at64 x 5) (at64 m 5) &&
  Nat.ble (at64 x 6) (at64 m 6) && Nat.ble (at64 x 7) (at64 m 7) &&
  Nat.ble (at64 m 8) (at64 x 8) && Nat.ble (at64 x 9) (at64 m 9) &&
  Nat.ble (at64 x 10) (at64 m 10) && Nat.ble (at64 m 11) (at64 x 11) &&
  Nat.ble (at64 x 12) (at64 m 12) && Nat.ble (at64 x 13) (at64 m 13)
variable {x y z u v0 t W H P d m : ℕ} {a b c : ℝ} {i j k : Branch} {X Y Z : Interval}

theorem promoted (g : wider x u = true) (h : Data x i a) : Data u i a := by
  simp only [wider,Bool.and_eq_true,Nat.ble_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨A,B⟩,C⟩,D⟩,E⟩,F⟩,G⟩,I⟩,J⟩,K⟩ := g
  have U := h.μ rfl
  have V := h.μdd rfl
  exact ⟨⟨(mono A).trans h.coord.1,h.coord.2.trans (mono B)⟩,
    h.φ.trans (mono C),h.β.trans (mono D),fun _ => ⟨(mono E).trans U.1,U.2.trans (mono F)⟩,
    h.βdd.trans (mono G),fun _ => ⟨(mono I).trans V.1,V.2.trans (mono J)⟩,h.μ2.trans (mono K)⟩

structure Range (x : ℕ) (i : Branch) (X : Interval) : Prop where
  smooth : ∀ r ∈ X.pts, i.At r
  valid : ∀ r ∈ X.pts, 0<r ∧ (Jet.dot.v r)^2 < 1
  data : ∀ r ∈ X.pts, Data x i r

theorem promote (g : wider x u = true) (l : Track x i X a) : Range u i X :=
  ⟨l.smooth,l.valid,fun _ e => promoted g (l.data _ e)⟩
variable {G D : J} {r : ℕ}
theorem overBox_of (l : Range x i X) (s2 : Range y j Y) (n : Range z k Z)
    (e : (grams (box x) (box y) (box z)).ok = true)
    (q : roots (grams (box x) (box y) (box z)).i d m = true) :
    overBox X Y Z (grams (box x) (box y) (box z)) (G13.denom d m) := by
  intro r hr s hs t ht
  have g := (l.data r hr).good.grams (s2.data s hs).good (n.data t ht).good
  obtain ⟨p,h,o⟩ := roots_sound g e q
  refine ⟨p,g,fun _ => ?_⟩
  rw [← v_add d] at h
  rw [← v_add (m+1)] at o
  exact ⟨h,o⟩

theorem pure_of (l : Range x i X) (m : Range y j Y) (n : Range z k Z)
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

def guard (x y z W H P : ℕ) :=
  let g := grams (box x) (box y) (box z)
  let D := G13.denom (at64 H 0) (at64 H 1)
  let test := fun (l : Mark) j => l.ok && Nat.beq l.code (at64 P j)
  g.ok && roots g.i (at64 H 0) (at64 H 1) &&
    test (curve x y z g D W) 0 && test (curve y z x g D W) 1 && test (curve z x y g D W) 2

def sumLoss (x y z P : ℕ) :=
  err (at64 P 0) (span x) + (err (at64 P 1) (span y) + err (at64 P 2) (span z))

theorem paid (l : Track x i X a) (q : Track y j Y b) (n : Track z k Z c)
    (s : Shift i j k W) (w1 : wider x u=true) (w2 : wider y v0=true) (w3 : wider z t=true)
    (g : guard u v0 t W H P=true) :
    Face.P13.Local i j k X Y Z (w (sumLoss x y z P)) := by
  simp only [guard,Bool.and_eq_true,Nat.beq_eq] at g
  obtain ⟨⟨⟨⟨a1,a2⟩,f1,e1⟩,f2,e2⟩,f3,e3⟩ := g
  have U := promote w1 l
  have V := promote w2 q
  have T := promote w3 n
  have h := overBox_of U V T a1 a2
  refine ⟨_,_,_,pure_of U V T s h f1,pure_of V T U s.rot h.rot f2,
    pure_of T U V s.rot.rot h.rot.rot f3,?_⟩
  have add (a b : ℕ) : w (a+b) = w a + w b := by rw [w,w,w,Nat.cast_add,add_div]
  rw [sumLoss,← e1,← e2,← e3,add,add,add_assoc]
  exact add_le_add (l.err _) (add_le_add (q.err _) (n.err _))

theorem inherited {p : Row} (w1 : wider x u=true) (w2 : wider y v0=true) (w3 : wider z t=true)
    (g : guard u v0 t W H P=true) (r : p.check x y z d m (sumLoss x y z P)=true) :
    proved x y z W p := by
  intro i j k X Y Z a b c l q n s
  exact ⟨_,paid l q n s w1 w2 w3 g,
    p.sound l.knot q.knot n.knot (l.valid _ (Interval.tip_mem l.tip)).2
    (q.valid _ (Interval.tip_mem q.tip)).2 (n.valid _ (Interval.tip_mem n.tip)).2 r⟩
end
end T31.Sorted

-- The local theorem audit includes private lemmas.
