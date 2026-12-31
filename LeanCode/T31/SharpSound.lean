module
public import T31.Equate13
public import T31.SharpCore
public import T31.RedArcProof
@[expose] public section
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace T31.Sorted
open Speed Fix Fix.G13 Face
variable {x y z d u l W H P : ℕ} {a b c : ℝ} {i j k : Branch}
def certified (p : Row) (x y z d u l : ℕ) :=
  let a := point x
  let b := point y
  let c := point z
  let g := gram a b c
  let t := val x y z
  (g.ok && roots g.i d u && Nat.blt 0 d) &&
  (t.ok && Nat.ble (Nat.add (Nat.sub C G.H) (Nat.add l p.f)) t.code) &&
  (sharp a b c d u p.x && sharp b a c d u p.y && sharp c a b d u p.z)

theorem scoreSharp {p : Row} (xx : Knot x i a) (yy : Knot y j b) (zz : Knot z k c)
    (hx : (Jet.dot.v a)^2 < 1) (hy : (Jet.dot.v b)^2 < 1) (hz : (Jet.dot.v c)^2 < 1)
    (ok : certified p x y z d u l = true) :
    p.Correct i j k a b c (w l) := by
  simp only [certified,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨e,g⟩,h⟩,q,r⟩,⟨ab,ba⟩,ca⟩ := ok
  have E := roots_sound (xx.good.gram yy.good zz.good) e g
  have G : Root d u (Δ (Jet.dot.v a) (Jet.dot.v b) (Jet.dot.v c)) := ⟨E.1,h,E.2⟩
  refine ⟨p.score (xx.val yy zz) q r,sharp_angle_le xx.good yy.good zz.good hy hz G ab,?_,
    sharp_angle_le zz.good xx.good yy.good hx hy G.cab ca⟩
  rw [Face.angle_swap]
  exact sharp_angle_le yy.good xx.good zz.good hx hz G.bac ba

def directTest (x y z W H : ℕ) (p : Row) :=
  let d := at64 H 2
  let u := at64 H 3
  let g := grams (box x) (box y) (box z)
  let D := G13.denom d u
  (g.ok && roots g.i d u) &&
  ((curve x y z g D W).ok && (curve y z x g D W).ok && (curve z x y g D W).ok) &&
  certified p x y z (at64 H 0) (at64 H 1) (G13.total x y z g D W)
theorem directSharp {p : Row} (h : directTest x y z W H p = true) : proved x y z W p := by
  intro i j k X Y Z a b c l m n s
  simp only [directTest,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ok,rt⟩,⟨e,f⟩,g⟩,v⟩ := h
  have B := G13.overBox_of l m n ok rt
  exact ⟨_,local_of l m n s B e f g,
    scoreSharp l.knot m.knot n.knot (l.valid _ (Interval.tip_mem l.tip)).2
    (m.valid _ (Interval.tip_mem m.tip)).2 (n.valid _ (Interval.tip_mem n.tip)).2 v⟩

theorem inheritedSharp {p : Row} {f g h : ℕ}
    (w1 : wider x f=true) (w2 : wider y g=true) (w3 : wider z h=true)
    (a : guard f g h W H P=true) (r : certified p x y z d u (sumLoss x y z P)=true) :
    proved x y z W p := by
  intro i j k X Y Z a' b c l q n s
  exact ⟨_,paid l q n s w1 w2 w3 a,
    scoreSharp l.knot q.knot n.knot (l.valid _ (Interval.tip_mem l.tip)).2
    (q.valid _ (Interval.tip_mem q.tip)).2 (n.valid _ (Interval.tip_mem n.tip)).2 r⟩

theorem readSharp (r : G16.Core.Roof) {n : ℕ} (prep : r.prepared = true)
    (ok : r.sharpChunk 0 n = true) {t : ℕ} (ht : t < n) : r.concrete.right t := by
  rw [G16.Core.Roof.prepared_eq,Roof.prepared,Bool.and_eq_true] at prep
  rw [G16.Core.Roof.sharpChunk,G16.every_eq] at ok
  have o := Lanes.all_true ok t ht
  have val (a : ℕ) (f : ℕ → Bool) : G16.Core.Roof.value a f = f a := by cases a <;> rfl
  simp only [zero_add,G16.Core.Roof.sharpFast,val] at o
  cases h : Nat.beq (r.slot t) 65535 <;> rw [h] at o
  · simp only [Bool.cond_false,Bool.and_eq_true,Nat.blt_eq] at o
    obtain ⟨⟨⟨⟨i,x⟩,y⟩,z⟩,w⟩ := o
    let q := r.cells (r.slot t)
    have A := r.concrete.enlarge (a:=r.first t) (q:=q) (j:=0) prep.1 x
    have B := r.concrete.enlarge (a:=r.next t) (q:=q) (j:=1) prep.1 y
    have C := r.concrete.enlarge (a:=r.last t) (q:=q) (j:=2) prep.1 z
    let H := field r.geom.hints 256 t
    intro _ _ _ _ _ _ _ _ _ p q1 s m
    exact inheritedSharp (p:=row r.concrete.geom t) (d:=at64 H 0) (u:=at64 H 1) A B C (Lanes.all_true prep.2 _ i) w p q1 s m
  · intro _ _ _ _ _ _ _ _ _ p q1 s m
    exact directSharp (p:=row r.concrete.geom t) (x:=r.knot (r.first t)) (y:=r.knot (r.next t)) (z:=r.knot (r.last t)) (W:=r.geom.W) (H:=field r.geom.hints 256 t) o p q1 s m
end T31.Sorted
