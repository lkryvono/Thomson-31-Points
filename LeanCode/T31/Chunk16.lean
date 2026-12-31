module
public import T31.Trial16

@[expose] public section
namespace T31.Trial
noncomputable section
/-- Keep elaboration of adjacent ranges from unfolding the arithmetic checker. -/
structure Chunk (p : ℕ → Bool) (start n : ℕ) : Prop where
  proof : All p start n
theorem Chunk.merge {p : ℕ → Bool} {start n m : ℕ}
    (h : Chunk p start n) (g : Chunk p (start+n) m) : Chunk p start (n+m) :=
  ⟨h.proof.append g.proof⟩
end
end T31.Trial
