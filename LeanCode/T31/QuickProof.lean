module
public import T31.Quick
public import T31.PlainDeletes

@[expose] public section

namespace T31.Labels.Plain
open CaseGeometry Face
variable (p : Table) (c : Cert)

private theorem choose_nat (b : Bool) (x y : ℕ) :
    (bif b then x else y) = (if b = true then x else y) := by cases b <;> rfl
theorem stars_eq (v y n x l : ℕ) :
    stars p c v y n x l = total p c (wedges v y n x l) := by
  induction n generalizing x l with
  | zero => rfl
  | succ n ih =>
    simp only [stars,wedges,choose_nat,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,ih]
    by_cases h : v < x ∧ v < (if n = 0 then y else l%256-97)
    · rw [if_pos h,if_pos h];rfl
    · rw [if_neg h,if_neg h]

theorem total_append (x y : List Trio) :
    total p c (x++y) = total p c x + total p c y := by
  induction x with
  | nil => simp [total]
  | cons x l ih => simp only [List.cons_append,total,ih,add_assoc]

theorem gather_eq (n v s : ℕ) :
    gather p c n v s = total p c (spins n v s) := by
  induction n generalizing v s with
  | zero => rfl
  | succ n ih => simp only [spins,gather,stars_eq,ih,total_append]

theorem quick_deletes {p : Table} {c : Cert} (ok : quick p c = true) :
    Deletes p.rates c.code := by
  intro price T hp Y A σ g b r
  have num := (A.counts g.admiss (by norm_num) b.cap g.facial).2.2.1
  have len : (faces c.code).length = 58 := by
    simpa only [List.length_map,Finset.length_toList,num] using r.tiles.length_eq
  apply accepted hp g b r
  unfold accept net
  rw [len]
  unfold quick at ok
  rw [gather_eq] at ok
  exact ok
end T31.Labels.Plain

-- The local theorem audit includes private lemmas.
