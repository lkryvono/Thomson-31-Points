module
public import T31.SharpCore
@[expose] public section
noncomputable section
namespace G16.Box
open G16.Speed

structure Grid where
  N : Nat
  W : Nat
  n : Nat

/-- Only addresses and four values cross the public boundary. The certifying
parent, direct-check bit, Gram hints and partial sums stay local. -/
structure Tile where
  size : Nat
  ids : Nat
  f : Nat
  x : Nat
  y : Nat
  z : Nat
structure Evidence where
  P : Nat
  heads : Nat
  cells : Nat
  slot : Nat
  hints : Nat

def Tile.axis (v : Tile) (j r : Nat) := field v.ids 16 (3*j+r)
def Tile.roof (v : Tile) (a : Grid) (w : Evidence) : Core.Roof :=
  ⟨⟨a.N,a.W,w.hints,v.f,v.x,v.y,v.z⟩,w.P,a.n,w.heads,field w.cells 344,field w.slot 16,
    fun j => v.axis j 0,fun j => v.axis j 1,fun j => v.axis j 2⟩
def Tile.Valid (v : Tile) (a : Grid) : Prop :=
  ∃ w, (v.roof a w).prepared = true ∧ ((v.roof a w).sharpChunk 0 v.size = true ∨ (v.roof a w).chunk 0 v.size = true)

abbrev Store := Nat → Tile
def Good (a : Grid) (s : Store) (l u : Nat) := ∀ j, l≤j → j<u → (s j).Valid a
def join (m : Nat) (s t : Store) : Store :=
  fun i => bif Nat.blt i m then s i else t i
theorem leaf {a : Grid} {v : Tile} (i k : Nat) (h : v.Valid a) :
    Good a (fun _ => v) i k := fun _ _ _ => h
theorem merge {a : Grid} {s t : Store} {l u : Nat} (m : Nat) (x : Good a s l m)
    (y : Good a t m u) : Good a (join m s t) l u := by
  intro i b d
  unfold join
  cases h : Nat.blt i m
  · have g : m ≤ i := by
      by_cases e : i<m
      · have := Nat.blt_eq.mpr e
        simp [h] at this
      · omega
    exact y _ g d
  · exact x _ b (Nat.blt_eq.mp h)
end G16.Box
end
