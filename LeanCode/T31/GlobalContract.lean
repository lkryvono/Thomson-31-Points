module
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace T31.Hull27
abbrev Vertex := Fin 31
abbrev AdjTable := Vertex → Vertex → Bool
variable {G H : AdjTable} {u v a b : Vertex}
def support (G : AdjTable) : Finset Vertex := univ.filter fun i => ∃ j, G i j = true

@[simp] theorem mem_support {i} : i ∈ support G ↔ ∃ j, G i j = true := by simp [support]
def hood (G : AdjTable) (i : Vertex) : Finset Vertex := univ.filter fun j => G i j = true
@[simp] theorem hood_mem {G : AdjTable} {i j} : j ∈ hood G i ↔ G i j = true := by simp [hood]

def ClosedOn (G : AdjTable) (s : Finset Vertex) (P : Vertex → Prop) : Prop :=
  ∀ x y, x ∈ s → y ∈ s → G x y = true → P x → P y

def Linked (G : AdjTable) (s : Finset Vertex) : Prop :=
  ∀ P, ClosedOn G s P → ∀ x ∈ s, P x → ∀ y ∈ s, P y
end T31.Hull27

-- The local theorem audit includes private lemmas.
