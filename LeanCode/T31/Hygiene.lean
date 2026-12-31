module
meta import T31Reader
public import T31.CapacityAll

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
noncomputable section

def Clear (x : Nat) := ∀ i, bit x i 31=false
def Tidy (s : State31) := ∀ j, j<4 → Clear (holes s j)

namespace Clear
variable {x y w : Nat}
theorem small (h : Clear x) (w : Nat) : Small w x := smallFrom (fun i _ => h i)
theorem ofBound (h : Small w x) (ok : FitsWord w x) : Clear x := by
  intro i
  by_cases q : i<w
  · exact smallBit h q
  exact noHigh ok (by omega)
theorem zero : Clear 0 := fun _ => Nat.zero_testBit _
theorem left (a : Clear x) (y : Nat) : Clear (x &&& y) :=
  fun i => by simp only [bit,Nat.testBit_and,show x.testBit (32*i+31)=false from a i,Bool.false_and]
theorem right (x : Nat) (a : Clear y) : Clear (x &&& y) := Nat.and_comm y x ▸ a.left _
theorem join (a : Clear x) (b : Clear y) : Clear (x ||| y) :=
  fun i => smallBit (lowOr (a.small (i+1)) (b.small _)) (Nat.lt_succ_self i)
theorem diff (a : Clear x) (b : Clear y) : Clear (x ^^^ y) :=
  fun i => smallBit (lowXor (a.small (i+1)) (b.small _)) (Nat.lt_succ_self i)
theorem remove (a : Clear x) (y : Nat) : Clear (cut x y) :=
  fun i => smallBit (lowCut (a.small (i+1)) _) (Nat.lt_succ_self i)
theorem switch (a : Clear x) (b : Clear y) (m : Nat) : Clear (mux m x y) :=
  b.diff ((a.diff b).left _)
theorem shiftL (a : Clear x) (n : Nat) : Clear (x <<< (32*n)) := by
  intro i
  rw [bit,Nat.testBit_shiftLeft]
  by_cases q : n≤i
  · rw [decide_eq_true (by omega),Bool.true_and,show 32*i+31-32*n=32*(i-n)+31 by omega]
    exact a _
  rw [decide_eq_false (by omega),Bool.false_and]
theorem shiftR (a : Clear x) (n : Nat) : Clear (x >>> (32*n)) := by
  intro i
  rw [bit,Nat.testBit_shiftRight,show 32*n+(32*i+31)=32*(i+n)+31 by omega]
  exact a _
end Clear

namespace Tidy
variable {s : State31}

theorem slideAt (h : Tidy s) (b : Bool) (x n : Nat) :
    Tidy (slide b s ⟨x,32*n⟩) := by
  intro j hj
  have a := h j hj
  have m := a.left (selected s.active x)
  rw [holes,slide_col]
  apply (a.diff m).join
  cases b
  · exact m.shiftL _
  · exact m.shiftR _

theorem spreadAt (h : Tidy s) (x n : Nat) : Tidy (spread31 s ⟨x,32*n⟩) := by
  intro j hj
  have a := h j hj
  rw [holes,fill_col]
  exact a.join (Clear.right _ (a.shiftL n))

theorem iterate (n : Nat) (s : State31) (f : Nat → State31 → State31) (h : Tidy s)
    (step : ∀ i r, Tidy r → Tidy (f i r)) :
    Tidy (Nat.rec (motive := fun _ => State31) s f n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step _ _ ih

theorem down (h : Tidy s) (o z n : Nat) : Tidy (down31 s o z n) := by
  apply iterate _ _ _ h
  intro i r q
  have a := q.slideAt true (Nat.mul (Nat.land o (Nat.shiftRight z i)) 4294967295) (2^i)
  rw [←Nat.shiftLeft_eq] at a
  exact a

theorem up (h : Tidy s) (o z n : Nat) : Tidy (up31 s o z n) := by
  apply iterate _ _ _ h
  intro j r q
  let i := n-j.succ
  have a := q.slideAt false (Nat.mul (Nat.land o (Nat.shiftRight z i)) 4294967295) (2^i)
  rw [←Nat.shiftLeft_eq] at a
  exact a

theorem fill (h : Tidy s) (o n : Nat) : Tidy (fill31 s o n) := by
  apply iterate _ _ _ h
  intro i r q
  have a := q.spreadAt o (2^i)
  rw [←Nat.shiftLeft_eq] at a
  exact a

theorem trim (h : Tidy s) : Tidy (trim31 s) := by
  intro j hj
  rw [holes,trim_col]
  apply Clear.right
  split
  · exact Clear.zero
  · exact h j hj

theorem before {r : Run31} (h : Tidy r.frontier) : Tidy (beforeBranch r) :=
  (h.up _ _ _).fill _ _
end Tidy
end
end T31.Search.Packed
