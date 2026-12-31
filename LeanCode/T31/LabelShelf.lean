module
public import T31.Quick
public import T31.Plainedge1

@[expose] public section
namespace T31.Labels.Shelf
/-- Each leaf exports just the words and an existential witness theorem. -/
def Valid (w : List Nat) : Prop :=
  ∃ l : List Plain.Cert, l.map Plain.Cert.code = w ∧ l.all (Plain.quick edge1Plain) = true

structure Book where
  read : Nat → List Nat
  words : List Nat
def single (w : List Nat) : Book := ⟨fun _ => w, w⟩
def combine (n : Nat) (x y : Book) : Book :=
  ⟨fun k => bif Nat.blt k n then x.read k else y.read k, x.words ++ y.words⟩
def Sound (b : Book) : Prop :=
  (∀ k s, s ∈ b.read k → s ∈ b.words) ∧
  ∀ s ∈ b.words, ∃ c : Plain.Cert, c.code = s ∧ Plain.quick edge1Plain c = true

theorem leaf {w : List Nat} (h : Valid w) : Sound (single w) := by
  obtain ⟨l,rfl,h⟩ := h
  refine ⟨fun _ _ m => m,?_⟩
  intro s hs
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp hs
  exact ⟨c,rfl,List.all_eq_true.mp h c m⟩
theorem node {x y : Book} (n : Nat) (a : Sound x) (b : Sound y) : Sound (combine n x y) := by
  constructor
  · intro k s hs
    change s ∈ (bif Nat.blt k n then x.read k else y.read k) at hs
    apply List.mem_append.mpr
    cases t : Nat.blt k n <;> rw [t] at hs
    · exact .inr (b.1 k s hs)
    · exact .inl (a.1 k s hs)
  · intro s hs
    rcases List.mem_append.mp hs with l|r
    · exact a.2 s l
    · exact b.2 s r
end T31.Labels.Shelf
