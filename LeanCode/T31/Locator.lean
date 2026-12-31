module
public import T31.LabelShelf
@[expose] public section
namespace T31.Labels.Shelf
def hit (b : Book) (x : Nat × Nat) :=
  match (b.read (x.1/100))[x.1%100]? with
  | none => false
  | some n => Nat.beq x.2 n

theorem mem {b : Book} (h : Sound b) (x : Nat × Nat) (e : hit b x = true) :
    x.2 ∈ b.words := by
  apply h.1 (x.1/100)
  unfold hit at e
  split at e
  · contradiction
  · rename_i n q
    rw [Nat.beq_eq.mp e]
    exact List.mem_of_getElem? q

theorem members {b : Book} (h : Sound b) {l : List (Nat × Nat)}
    (e : l.all (hit b) = true) :
    ∀ x ∈ l.map Prod.snd, x ∈ b.words := by
  intro x hx
  obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
  exact mem h y (List.all_eq_true.mp e y m)
end T31.Labels.Shelf
