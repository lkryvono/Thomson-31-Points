module
public import T31.Vertex13
public import T31.Area13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix.G13
open Speed
open Face (Interval Jet Branch Δ)
noncomputable section

def verify (x y z W H : ℕ) (p : Row) :=
  let d := at64 H 2
  let u := at64 H 3
  let g := grams (box x) (box y) (box z)
  let D := denom d u
  (g.ok && roots g.i d u) &&
  ((curve x y z g D W).ok && (curve y z x g D W).ok && (curve z x y g D W).ok) &&
  p.check x y z (at64 H 0) (at64 H 1) (total x y z g D W)

variable {i j k : Branch} {x y z W H : ℕ} {a b c : ℝ} {X Y Z : Interval} {p : Row}

theorem verify_sound (l : Track x i X a) (m : Track y j Y b) (n : Track z k Z c)
    (s : Shift i j k W) (h : verify x y z W H p = true) :
    ∃ L, Face.P13.Local i j k X Y Z L ∧ p.Correct i j k a b c L := by
  simp only [verify,Bool.and_eq_true] at h
  obtain ⟨⟨⟨ok,rt⟩,⟨e,f⟩,g⟩,v⟩ := h
  have B := overBox_of l m n ok rt
  exact ⟨_,local_of l m n s B e f g,
    p.sound l.knot m.knot n.knot (l.valid _ (Interval.tip_mem l.tip)).2
    (m.valid _ (Interval.tip_mem m.tip)).2 (n.valid _ (Interval.tip_mem n.tip)).2 v⟩

theorem face_price {r u v fee : ℝ}
    (hr : r ∈ X.pts) (hu : u ∈ Y.pts) (hv : v ∈ Z.pts)
    (hi : 0 ≤ i.w) (hj : 0 ≤ j.w) (hk : 0 ≤ k.w)
    (scores : ∀ a, X.tip a → ∀ b, Y.tip b → ∀ c, Z.tip c →
      ∃ (x y z W H : ℕ) (p : Row), Track x i X a ∧ Track y j Y b ∧ Track z k Z c ∧
        Shift i j k W ∧ verify x y z W H p = true ∧ fee ≤ p.total i j k a b c) :
    fee ≤ sc*Branch.value i j k r u v := by
  rw [mul_comm,← div_le_iff₀ pos]
  apply Face.P13.local_lower hr hu hv
  intro a ha b hb c hc
  obtain ⟨x,y,z,W,H,p,l,m,n,e,q,t⟩ := scores a ha b hb c hc
  obtain ⟨L,h,g⟩ := verify_sound l m n e q
  exact ⟨L,h,p.lower g hi hj hk (by rw [mul_div_cancel₀ _ pos.ne'];exact t)⟩

def row (v : G.Geometry) (i : ℕ) : Row := ⟨G.get v.f i,G.get v.x i,G.get v.y i,G.get v.z i⟩
def test (v : G.Geometry) (n ix iy iz : ℕ) :=
  verify (G.node v.N ix) (G.node v.N iy) (G.node v.N iz) v.W (field v.hints 256 n) (row v n)
def useNode (V : G.Geometry) (n : ℕ) :=
  test V n (Nat.mod n 162) (G.jOf (Nat.div n 162)) (G.kOf (Nat.div n 162))
end
end T31.Fix.G13
