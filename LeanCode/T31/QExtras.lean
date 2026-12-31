module
public import T31.MasterIndex
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace T31.Exit6
open Labels.Shelf
def Readable (b : Book) : Prop := ∀ k s, s ∈ b.read k → s ∈ b.words
theorem single_ok (l : List Nat) : Readable (single l) := fun _ _ h => h
theorem add_ok {x y : Book} (n : Nat) (a : Readable x) (b : Readable y) : Readable (combine n x y) := by
  intro k s hs
  change s ∈ (bif Nat.blt k n then x.read k else y.read k) at hs
  apply List.mem_append.mpr
  cases t : Nat.blt k n <;> rw [t] at hs
  · exact .inr (b k s hs)
  · exact .inl (a k s hs)

theorem read_ok {b : Book} (h : Readable b) (x : Nat × Nat) (e : hit b x = true) :
    x.2 ∈ b.words := by
  apply h (x.1/100)
  unfold hit at e
  split at e
  · contradiction
  · rename_i n q
    rw [Nat.beq_eq.mp e]
    exact List.mem_of_getElem? q

theorem readAt {b : Book} (h : Readable b) {i j : Nat} (e : hit b (i,j) = true) :
    j ∈ b.words := read_ok h (i,j) e

structure Rest where
  near : Book
  edge : Book
  ends : Book
def Rest.knows (r : Rest) (s : Nat) : Prop :=
  s ∈ ProductionBook.words ∨ s ∈ r.near.words ∨ s ∈ r.edge.words ∨ s ∈ r.ends.words
def Rest.fetch (r : Rest) (x : Nat × Nat) :=
  bif Nat.blt x.1 45132 then hit ProductionBook x else
  bif Nat.blt x.1 46897 then hit r.near (x.1-45132,x.2) else
  bif Nat.blt x.1 46899 then hit r.edge (x.1-46897,x.2) else
  bif Nat.blt x.1 48318 then hit r.near (x.1-45134,x.2) else hit r.ends (x.1-48318,x.2)
def Rest.Good (r : Rest) := Readable r.near ∧ Readable r.edge ∧ Readable r.ends
theorem Rest.under {r : Rest} (ok : r.Good) (x : Nat × Nat) (a : r.fetch x = true) :
    r.knows x.2 := by
  unfold knows
  unfold fetch at a
  cases e : Nat.blt x.1 45132 <;> simp only [e,cond_true,cond_false] at a
  · cases e : Nat.blt x.1 46897 <;> simp only [e,cond_true,cond_false] at a
    · cases e : Nat.blt x.1 46899 <;> simp only [e,cond_true,cond_false] at a
      · cases e : Nat.blt x.1 48318 <;> simp only [e,cond_true,cond_false] at a
        · exact .inr (.inr (.inr (readAt (b:=r.ends) ok.2.2 a)))
        · exact .inr (.inl (readAt (b:=r.near) ok.1 a))
      · exact .inr (.inr (.inl (readAt (b:=r.edge) ok.2.1 a)))
    · exact .inr (.inl (readAt (b:=r.near) ok.1 a))
  · exact .inl (read_ok ProductionGood.1 x a)

theorem Rest.all {r : Rest} (ok : r.Good) {l : List (Nat × Nat)}
    (e : l.all r.fetch = true) : ∀ i ∈ l.map Prod.snd, r.knows i := by
  intro i hi
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp hi
  exact Rest.under ok x (List.all_eq_true.mp e _ m)
end T31.Exit6
end
