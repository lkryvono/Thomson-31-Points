module
public import T31.Memo16
@[expose] public section
noncomputable section
namespace G16.Trial
open Lanes
/-- Proof pages can use a separate kernel invocation for each group. -/
def All (p : Nat → Bool) (start n : Nat) := every (fun i => p (start+i)) n = true

theorem count_ok (p : Nat → Bool) (n : Nat) :
    every p n = true ↔ ∀ i, i<n → p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · intro h i hi
      by_cases e : i=n
      · exact e.symm ▸ h.2
      · exact h.1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega),h n (by omega)⟩

theorem All.get {p : Nat → Bool} {a n : Nat} (h : All p a n) (i : Nat)
    (l : a≤i) (u : i<a+n) : p i = true := by
  have t := (count_ok (fun k => p (a+k)) n).mp h (i-a) (by omega)
  rwa [Nat.add_sub_of_le l] at t

theorem All.append {p : Nat → Bool} {a n m : Nat}
    (h : All p a n) (k : All p (a+n) m) : All p a (n+m) := by
  apply (count_ok _ _).mpr
  intro i hi
  by_cases e : i<n
  · exact h.get _ (by omega) (by omega)
  · exact k.get _ (by omega) (by omega)

theorem All.out {p : Nat → Bool} {n : Nat} (h : All p 0 n) : every p n = true :=
  (count_ok p n).mpr fun i hi => h.get i (Nat.zero_le _) (by omega)

theorem Tape.checked (d : Tape) (m : Nat → Nat) (p : Points)
    (q : All d.lookup 0 d.count) (r : All d.above 0 d.count)
    (z : All (d.charge m) 0 d.count) (w : All d.labels 0 d.count)
    (e : All d.bills 0 d.count) (v : All p.check 0 p.cache.size)
    (b : All (p.refs d) 0 d.count) : d.verifyFast m p = true := by
  simp only [Tape.verifyFast,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨q.out,r.out⟩,z.out⟩,w.out⟩,e.out⟩,v.out⟩,b.out⟩

structure Program where
  g : Grid
  W : Nat
  T : Nat
  f : Bool
  pool : Nat → Axes.Segment
  dim : Nat

namespace Program
variable (s : Program)
def Row (i j k : Nat) := Fast s.g s.W s.T s.f s.pool s.dim i j k
def Patch (a n : Nat) := ∀ r, a≤r → r<a+n →
  s.Row ((r/s.g.size)/s.g.size) ((r/s.g.size)%s.g.size) (r%s.g.size)
def Full := s.Patch 0 (s.g.size*s.g.size*s.g.size)
def choose (d : Tape) : Tape :=
  ⟨d.count,d.atId,s.pool,s.dim,s.g,s.W,s.f⟩
def atRow (d : Tape) (addr : Nat → Nat) (i : Nat) :=
  (s.choose d).target s.T (addr i) ((i/s.g.size)/s.g.size) ((i/s.g.size)%s.g.size) (i%s.g.size)
theorem Patch.make {a n : Nat} (d : Tape) (m : Nat → Nat) (p : Points) (addr : Nat → Nat)
    (h : (s.choose d).verifyFast m p = true)
    (u : All (s.atRow d addr) a n) : s.Patch a n := by
  intro i l r
  exact ⟨d.count,d.atId,m,p,addr i,h,u.get i l r⟩
variable {s}
theorem Patch.concat {a n m : Nat} (h : s.Patch a n) (k : s.Patch (a+n) m) :
    s.Patch a (n+m) := by
  intro i l r
  by_cases e : i<a+n
  · exact h i l e
  · exact k i (by omega) (by omega)
theorem Patch.mkOne {a : Nat}
    (h : s.Row ((a/s.g.size)/s.g.size) ((a/s.g.size)%s.g.size) (a%s.g.size)) :
    s.Patch a 1 := by
  intro r l u
  have : r=a := by omega
  exact this.symm ▸ h
end Program
end G16.Trial
