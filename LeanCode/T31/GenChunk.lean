module
public import T31.Batch16
@[expose] public section
namespace G16.Trial
structure Chunk (p : Nat → Bool) (start n : Nat) : Prop where
  proof : All p start n
theorem Chunk.merge {p : Nat → Bool} {start n m : Nat}
    (h : Chunk p start n) (g : Chunk p (start+n) m) : Chunk p start (n+m) :=
  ⟨h.proof.append g.proof⟩
end G16.Trial
