module
public import T31.Pilot.Join
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Pilot
open Wild Relay
noncomputable section

namespace Wheel
def plane (n i j : Nat) : Bool :=
  if i<31 then decide ((i=0 ∧ 0 < j ∧ j ≤ n) ∨ ((0<i ∧ i ≤ n) ∧ j=0) ∨
    ((0 < j ∧ j ≤ n) ∧ i=(if j=n then 1 else j+1)))
  else decide (i=31 ∧ 0 < j ∧ j ≤ n)

def column (n : Nat) (w : List Nat) (i j : Nat) :=
  if i<35 then plane n i j
  else if i<39 then decide ((n::w)[j]?.getD 0=i-31)
  else false

def tab (f : Nat → Bool) : Nat → Nat
 | 0 => 0
 | k+1 => tab f k ||| (if f k then 2^k else 0)

def header (n : Nat) (w : List Nat) :=
  collect (fun i => if i<35 then tab (plane n i) 32 else tab (column n w i) 32) 40

theorem tabAt (f : Nat → Bool) (k j : Nat) (h : j<k) : (tab f k).testBit j=f j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [tab,Nat.testBit_or]
    by_cases q : j=k
    · subst j
      have low (m u : Nat) (le : m≤u) : (tab f m).testBit u=false := by
        induction m with
        | zero => simp [tab]
        | succ m hm =>
          rw [tab,Nat.testBit_or,hm (by omega)]
          cases f m <;> simp [Nat.testBit_two_pow,show m≠u by omega,show u≠m by omega]
      rw [low k k (Nat.le_refl k)]
      cases f k <;> simp [Nat.testBit_two_pow]
    · rw [ih (by omega)]
      cases f k <;> simp [Nat.testBit_two_pow,q,Ne.symm q]

theorem headerAt (n : Nat) (w : List Nat) (i j : Nat) (hi : i<40) (hj : j<32) :
    (header n w).testBit (32*i+j)=column n w i j := by
  rw [header,collectRead _ _ _ _ hi hj]
  split
  · rename_i h
    rw [tabAt _ _ _ hj,column,if_pos h]
  · rw [tabAt _ _ _ hj]

def key (w : List Nat) := w.foldl (fun u j => u*6+(j-3)) 0
def turn (w : List Nat) (r : Nat) (b : Bool) :=
  (List.range w.length).map (fun j =>
    w[if b then (r+w.length-j)%w.length else (r+j)%w.length]?.getD 0)
def unique (w : List Nat) :=
  (List.range w.length).all (fun r =>
    decide (key w ≤ key (turn w r false)) && decide (key w ≤ key (turn w r true)))
def fits (t : Tables31) (n : Nat) (w : List Nat) :=
  [4,5,6,7,8].all (fun g =>
    decide (((n::w).filter (· == g)).length ≤ classCount t g))

def starts (t : Tables31) (n : Nat) : Nat → List Nat → List Ticket
  | 0,w => if unique w then [(key w,header n w)] else []
  | k+1,w => [4,5,6,7,8].flatMap fun g =>
    if fits t n (g::w) then starts t n k (g::w) else []

theorem suffix {t : Tables31} {n : Nat} {p q : List Nat} (ok : fits t n (p++q)=true) :
    fits t n q=true := by
  rw [fits,List.all_eq_true] at ok ⊢
  intro g h
  have b := ok g h
  rw [decide_eq_true_eq] at b ⊢
  apply Nat.le_trans _ b
  simp only [List.filter_cons,List.filter_append]
  split <;> simp

theorem lastInduction {motive : List Nat → Prop} (p : List Nat) (nil : motive [])
    (snoc : ∀ l x, motive l → motive (l++[x])) : motive p := by
  have aux (q : List Nat) : motive q.reverse := by
    induction q with
    | nil => exact nil
    | cons x q ih => rw [List.reverse_cons];exact snoc _ x ih
  simpa only [List.reverse_reverse] using aux p.reverse

theorem found {t : Tables31} {n : Nat} (p q : List Nat)
    (bound : ∀ g∈p, g∈[4,5,6,7,8])
    (fit : fits t n (p++q)=true) (canon : unique (p++q)=true) :
    (key (p++q),header n (p++q))∈starts t n p.length q := by
  induction p using lastInduction generalizing q with
  | nil => simp [starts,show unique q=true from canon]
  | snoc p g ih =>
    have u := bound g (by simp)
    simp only [List.append_assoc,List.singleton_append] at fit canon ⊢
    rw [List.length_append,List.length_singleton,starts,List.mem_flatMap]
    refine ⟨g,u,?_⟩
    rw [if_pos (suffix fit)]
    exact ih _ (fun j h => bound j (by simp [h])) fit canon

theorem cover {t : Tables31} {n : Nat} (w : List Nat) (hw : w.length=n)
    (bound : ∀ g∈w, g∈[4,5,6,7,8]) (f : fits t n w=true) (u : unique w=true) :
    (key w,header n w)∈starts t n n [] := by
  simpa only [List.append_nil,hw] using found (t:=t) (n:=n) w [] bound
    (by simpa only [List.append_nil]) (by simpa only [List.append_nil])

end Wheel
end
end T31.Search.Packed.Pilot
