module
public import T31.GuardRow

@[expose] public section
namespace T31.One.Lane.Fix
open Cert Block
variable {q : B4.Pack} {n i r : ℕ} {a : ℕ → ℕ} {f : Cert.Face} {x : B4.Extra}
theorem Running.obtain_rowG {b c e : Row} {w : Slots} (u : Running q n f x a) (hi : i<3)
    (g : PartAtG b c e f.cp f.ep i r w) :
    ∃ v z, Projected q.r.d q.r.t (dir q.r.d n i) (atN (Slice b r 0) 12 0)
     (atN (Slice b r 0) 12 1) v z ∧ w = tabG b c e v z r := by
  obtain ⟨j,hj,eq,b0,rfl⟩ := g
  rw [b0,lowkey24 _ _ (by decide),lowkey24 _ _ (by decide)]
  exact ⟨_,_,u.project hi (test_strip u.pt hj eq),rfl⟩

end T31.One.Lane.Fix
