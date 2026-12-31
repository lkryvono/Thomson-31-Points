module
public import T31.Map16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP Face Face.P16
noncomputable section

/-- A batch total includes precisely the three coordinates carried in
the row, with the original target. No dependence on unused padding. -/
def Batch (s : Scheme) (f : Bool) (n T : ℕ) (X Y Z : Set ℝ) :=
  ∀ i<n, ∀ r ∈ X, ∀ u ∈ Y, ∀ v ∈ Z, Domain r u v → s.proves f (row T i) r u v
def sliceAxis (a : Tile) (b : ℕ) (R : Region) (j : ℕ) := R j ∩ span a.N b j

variable {s : Scheme} {f : Bool} {n T m U o : ℕ} {a : Tile} {b : ℕ} {R : Region}
variable {X Y Z : Set ℝ}
theorem in_tile :
    covers s f a b n T R ↔ Batch s f n T (sliceAxis a b R 0) (sliceAxis a b R 1) (sliceAxis a b R 2) := by
  constructor
  · intro h i hi r hr u hu v hv d
    exact h i hi r hr.1 u hu.1 v hv.1 d ⟨hr.2,hu.2,hv.2⟩
  · intro h i hi r hr u hu v hv d l
    exact h i hi r ⟨hr,l.1⟩ u ⟨hu,l.2.1⟩ v ⟨hv,l.2.2⟩ d

theorem due_swap (s : Scheme) (x j : ℕ) (r u v : ℝ) :
    due s x j r v u = due s x j r u v := side_swap .. 

theorem proves_iff (s : Scheme) (f : Bool) (x : ℕ) (r u v : ℝ) :
    s.proves f x r u v ↔
      (target f x:ℝ) ≤ due s x 0 r u v + due s x 1 u v r + due s x 2 v r u := Iff.rfl

theorem Batch.shorten (h : Batch s f m U X Y Z) {x y z : Set ℝ}
    (hx : x ⊆ X) (hy : y ⊆ Y) (hz : z ⊆ Z) : Batch s f m U x y z := by
  intro i hi r hr u hu v hv d
  exact h i hi r (hx hr) u (hy hu) v (hz hv) d

theorem Batch.copy (h : Batch s f m U X Y Z) (u : Uniform s)
    (e : reindex n T m U o 0 1 2 = true) : Batch s f n T X Y Z := by
  intro i hi r hr t ht v hv d
  obtain ⟨l,w,a,b,c⟩ := reindex.read (by decide) (by decide) (by decide) e hi
  rw [proves_iff,target,w,u _ _ _ _ (by decide) (by decide) a,u _ _ _ _ (by decide) (by decide) b,
    u _ _ _ _ (by decide) (by decide) c]
  exact h _ l r hr t ht v hv d

theorem Batch.swap (h : Batch s f m U Y X Z) (u : Uniform s)
    (e : reindex n T m U o 1 0 2 = true) : Batch s f n T X Y Z := by
  intro i hi r hr t ht v hv d
  obtain ⟨l,w,a,b,c⟩ := reindex.read (by decide) (by decide) (by decide) e hi
  rw [proves_iff,target,w,u _ _ _ _ (by decide) (by decide) a,u _ _ _ _ (by decide) (by decide) b,
    u _ _ _ _ (by decide) (by decide) c]
  rw [due_swap _ _ 1 r,due_swap _ _ 0 t,due_swap _ _ 2 v,add_comm (due _ _ 1 _ _ _)]
  exact h _ l t ht r hr v hv d.swap

theorem Batch.rot (h : Batch s f m U Y Z X) (u : Uniform s)
    (e : reindex n T m U o 2 0 1 = true) : Batch s f n T X Y Z := by
  intro i hi r hr t ht v hv d
  obtain ⟨l,w,a,b,c⟩ := reindex.read (by decide) (by decide) (by decide) e hi
  rw [proves_iff,target,w,u _ _ _ _ (by decide) (by decide) a,u _ _ _ _ (by decide) (by decide) b,
    u _ _ _ _ (by decide) (by decide) c]
  rw [add_assoc,add_comm (due _ _ 2 _ _ _)]
  exact h _ l t ht v hv r hr d.rot
end
end T31.Lanes
