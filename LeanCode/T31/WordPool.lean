module
public import T31.Orbit13
@[expose] public section
noncomputable section
namespace G16.Orbit
open Speed
/-- Each address stores the exact forward and reverse names, then the
signed objective plus 2^42. The first nibble is degree minus four. -/
structure Pool where
  data : Nat → Nat
  size : Nat
def Pool.get (p : Pool) (i : Nat) := field (p.data (Nat.div i 96)) 144 (Nat.mod i 96)
def Pool.score (p : Pool) (i : Nat) := (field (p.get i) 48 2:Int)-4398046511104
def Pool.matching (p : Pool) (i w : Nat) :=
  Nat.blt i p.size && (Nat.beq (field w 48 0) (field (p.get i) 48 0) ||
    Nat.beq (field w 48 0) (field (p.get i) 48 1)) &&
    Nat.beq (field w 48 3) (field (p.get i) 48 2)
def Pool.same (p : Pool) (x : Group) (i : Nat) :=
  decide (p.score i = (x i).score) && Nat.beq ((x i).n+2) ((p.get i)%16+4)
def Pool.band (p : Pool) (x : Group) (l n : Nat) :=
  Lanes.every (fun i => p.same x (l+i)) n
def Pool.Tied (p : Pool) (x : Group) (l u : Nat) :=
  ∀ i, l≤i → i<u → (x i).Valid ∧ p.score i = (x i).score ∧ (x i).n+2 = (p.get i)%16+4
theorem Pool.row {p : Pool} {x : Group} {l n : Nat}
    (h : p.band x l n = true) {i : Nat} (a : i<n) : p.same x (l+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [band,Lanes.every,Bool.and_eq_true] at h
    by_cases v : i<n
    · exact ih h.1 v
    · rw [show i=n by omega];exact h.2
theorem Pool.tie {p : Pool} {x : Group} {l u : Nat} (v : x.Sound l u)
    (h : p.band x l (u-l) = true) : p.Tied x l u := by
  intro i a b
  have t := p.row h (i:=i-l) (by omega)
  rw [Nat.add_sub_of_le a,same,Bool.and_eq_true,Nat.beq_eq] at t
  exact ⟨v i a b,of_decide_eq_true t.1,t.2⟩
theorem Pool.step {p : Pool} {x y : Group} {l u : Nat} (m : Nat) (a : p.Tied x l m) (b : p.Tied y m u) :
    p.Tied (join m x y) l u := by
  intro i s t
  unfold join
  cases h : Nat.blt i m
  · have g : m ≤ i := by
      by_cases z : i<m
      · have := Nat.blt_eq.mpr z
        simp [h] at this
      · omega
    exact b _ g t
  · exact a _ s (Nat.blt_eq.mp h)
end G16.Orbit
end
