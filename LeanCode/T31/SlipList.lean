module
public import T31.Receipts

@[expose] public section
set_option maxHeartbeats 1500000
namespace T31.Slip
noncomputable section
abbrev Blocks := List (ℕ × ℕ)
def holds (f : ℕ → Bool) (x : ℕ × ℕ) := batch f x.1 x.2
def posted (l : Blocks) (w : ℕ) := ∃ x ∈ l, ∃ i<x.2, Speed.field x.1 200 i=w

theorem any_word {f : ℕ → Bool} {l : Blocks} (ok : l.all (holds f) = true)
    {w : ℕ} (post : posted l w) : f w = true := by
  obtain ⟨x,u,i,s,rfl⟩ := post
  exact at_row (List.all_eq_true.mp ok _ u) s

theorem pack {f : ℕ → Bool} {x : ℕ × ℕ} {l : Blocks}
    (a : batch f x.1 x.2=true) (b : l.all (holds f)=true) :
    (x::l).all (holds f) = true := by
  rw [List.all_cons,holds,a,b]; rfl

theorem too {f : ℕ → Bool} {a b : Blocks} (x : a.all (holds f)=true) (y : b.all (holds f)=true) :
    (a++b).all (holds f)=true := by simp only [List.all_append,x,y,Bool.and_true]
end
end T31.Slip

-- The local theorem audit includes private lemmas.
