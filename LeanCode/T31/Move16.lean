module
public import T31.Reuse16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP Face Face.P16
noncomputable section

variable {s : Scheme} {f : Bool} {n T m U o : ℕ} {X Y Z : Set ℝ}
theorem Batch.back (h : Batch s f m U Z X Y) (u : Uniform s)
    (e : reindex n T m U o 1 2 0 = true) : Batch s f n T X Y Z := by
  intro i hi r hr t ht v hv d
  obtain ⟨l,w,a,b,c⟩ := reindex.read (by decide) (by decide) (by decide) e hi
  rw [proves_iff,target,w,u _ _ _ _ (by decide) (by decide) a,u _ _ _ _ (by decide) (by decide) b,
    u _ _ _ _ (by decide) (by decide) c]
  have z := h _ l v hv r hr t ht d.rot.rot
  rw [proves_iff,target] at z
  simpa only [add_assoc,add_comm,add_left_comm] using z

theorem Batch.yz (h : Batch s f m U X Z Y) (u : Uniform s)
    (e : reindex n T m U o 0 2 1 = true) : Batch s f n T X Y Z := by
  intro i hi r hr t ht v hv d
  obtain ⟨l,w,a,b,c⟩ := reindex.read (by decide) (by decide) (by decide) e hi
  rw [proves_iff,target,w,u _ _ _ _ (by decide) (by decide) a,u _ _ _ _ (by decide) (by decide) b,
    u _ _ _ _ (by decide) (by decide) c]
  rw [due_swap _ _ 0 r,due_swap _ _ 2 t,due_swap _ _ 1 v]
  have z := h _ l r hr v hv t ht d.rot.rot.swap
  rw [proves_iff,target] at z
  simpa only [add_assoc,add_comm,add_left_comm] using z

theorem Batch.xz (h : Batch s f m U Z Y X) (u : Uniform s)
    (e : reindex n T m U o 2 1 0 = true) : Batch s f n T X Y Z := by
  intro i hi r hr t ht v hv d
  obtain ⟨l,w,a,b,c⟩ := reindex.read (by decide) (by decide) (by decide) e hi
  rw [proves_iff,target,w,u _ _ _ _ (by decide) (by decide) a,u _ _ _ _ (by decide) (by decide) b,
    u _ _ _ _ (by decide) (by decide) c]
  rw [due_swap _ _ 2 r,due_swap _ _ 1 t,due_swap _ _ 0 v]
  have z := h _ l v hv t ht r hr d.rot.swap
  rw [proves_iff,target] at z
  simpa only [add_assoc,add_comm,add_left_comm] using z

/-- Each paid group specifies the three original regime numbers as well as
the current closed subintervals. Equal regime numbers are permitted. -/
structure Group where
  tile : Tile
  b : ℕ
  cell : ℕ → ℕ
  n : ℕ
  T : ℕ

namespace Group
variable (a t : Group) (g : Grid)

def region : Region := fun j => g.piece (a.cell j)
def valid (s : Scheme) (f : Bool) := covers s f a.tile a.b a.n a.T (a.region g)
def band (j : ℕ) := sliceAxis a.tile a.b (a.region g) j
def fromAxis (j k : ℕ) :=
  Nat.beq (a.cell j) (t.cell k) &&
  Nat.ble (at64 (pos t.tile.N k (lowerIndex t.b k)) 0)
          (at64 (pos a.tile.N j (lowerIndex a.b j)) 0) &&
  Nat.ble (at64 (pos a.tile.N j (upperIndex a.b j)) 0)
          (at64 (pos t.tile.N k (upperIndex t.b k)) 0)

theorem fits {j k : ℕ} (h : a.fromAxis t j k = true) : a.band g j ⊆ t.band g k := by
  simp only [fromAxis,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  intro r p
  have w : r ∈ g.piece (a.cell j) := p.1
  rw [h.1.1] at w
  exact ⟨w,(Fix.mono h.1.2).trans p.2.1,p.2.2.trans (Fix.mono h.2)⟩

def take (o x y z : ℕ) :=
  a.fromAxis t 0 x && a.fromAxis t 1 y && a.fromAxis t 2 z && reindex a.n a.T t.n t.T o x y z

inductive Perm where
  | copy | swap | rot | back | yz | xz

def link (o : ℕ) : Perm → Bool
  | .copy => a.take t o 0 1 2
  | .swap => a.take t o 1 0 2
  | .rot => a.take t o 2 0 1
  | .back => a.take t o 1 2 0
  | .yz => a.take t o 0 2 1
  | .xz => a.take t o 2 1 0

theorem sound (u : Uniform s) (h : t.valid g s f) (p : Perm)
    (z : a.link t o p = true) : a.valid g s f := by
  have paid := in_tile.mp h
  apply in_tile.mpr
  cases p <;> simp only [link,take,Bool.and_eq_true] at z <;> obtain ⟨⟨⟨x,y⟩,w⟩,e⟩ := z
  · exact (paid.copy u e).shorten (a.fits t g x) (a.fits t g y) (a.fits t g w)
  · exact (paid.swap u e).shorten (a.fits t g x) (a.fits t g y) (a.fits t g w)
  · exact (paid.rot u e).shorten (a.fits t g x) (a.fits t g y) (a.fits t g w)
  · exact (paid.back u e).shorten (a.fits t g x) (a.fits t g y) (a.fits t g w)
  · exact (paid.yz u e).shorten (a.fits t g x) (a.fits t g y) (a.fits t g w)
  · exact (paid.xz u e).shorten (a.fits t g x) (a.fits t g y) (a.fits t g w)
end Group
end
end T31.Lanes
