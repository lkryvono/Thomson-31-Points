module
public import T31.Combine16
public import T31.Wire16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Lanes
noncomputable section

/-- Cache keys include *all* point and interval fields. Equality of length
alone is insufficient at a branch boundary or for a different tariff. -/
structure Segment where
  k : ℕ
  a : Tile
  b : ℕ
  j : ℕ

namespace Segment
def left (t : Segment) := Lanes.pos t.a.N t.j (lowerIndex t.b t.j)
def right (t : Segment) := Lanes.pos t.a.N t.j (upperIndex t.b t.j)
def cell (t : Segment) := mid t.a.N t.a.D t.b t.j
def same (t v : Segment) :=
  Nat.beq t.k v.k && Nat.beq t.left v.left && Nat.beq t.right v.right && Nat.beq t.cell v.cell
def ok (c : Source) (f : Bool) (g : Grid) (W : ℕ) (t : Segment) :=
  c.segment f g W t.k t.a t.b t.j

theorem reuse {t v : Segment} (h : t.same v = true) (c : Source) (f : Bool) (g : Grid) (W : ℕ) :
    ok c f g W t = ok c f g W v := by
  simp only [same,Bool.and_eq_true,Nat.beq_eq,left,right,cell] at h
  obtain ⟨⟨⟨k,x⟩,y⟩,z⟩ := h
  have m (q : Partition) (u : ℕ) :
      money c.P f t.a.N t.a.D W t.b t.j (c.zone v.k) q u =
      money c.P f v.a.N v.a.D W v.b v.j (c.zone v.k) q u := by
    funext l
    simp only [money,bill,floor,ceil,point,coordInt,x,y,z]
  simp only [ok,Source.segment,physical,inBounds,safe,floor,ceil,point,coordInt,k,x,y,z,m]
end Segment

structure Cache where
  count : ℕ
  pool : ℕ → Segment
  pick : Segment → ℕ

namespace Cache
variable (d : Cache) (c : Source) (f : Bool) (g : Grid) (W : ℕ)
def verified := every (fun i => Segment.ok c f g W (d.pool i)) d.count
def hit (t : Segment) := Nat.blt (d.pick t) d.count && t.same (d.pool (d.pick t))
def leaf (cell : ℕ → ℕ) (a : Tile) (b n T : ℕ) :=
  header f a.N W n T && every (fun j => d.hit ⟨cell j,a,b,j⟩) 3

theorem got {a : Tile} {b n T : ℕ} {cell : ℕ → ℕ}
    (h : d.verified c f g W = true) (z : d.leaf f W cell a b n T = true) :
    c.checked f g W cell a b n T = true := by
  rw [leaf,Bool.and_eq_true] at z
  rw [Source.checked,Bool.and_eq_true]
  refine ⟨z.1,ofAll ?_⟩
  intro j hj
  have t := all_true z.2 j hj
  simp only [hit,Bool.and_eq_true,Nat.blt_eq] at t
  exact (Segment.reuse t.2 c f g W).trans (all_true h _ t.1)

def tree (cell : ℕ → ℕ) : Tree → Tile → ℕ → ℕ → ℕ → Bool
  | .close,a,b,n,T => d.leaf f W cell a b n T
  | .reject,_,_,_,_ => true
  | .fresh t z,_,_,n,T => tree cell z t 8 n T
  | .split z,a,_,n,T => every (fun k => tree cell (z k) a k n T) 8
  | .sparse m U _ z,a,b,n,T => d.leaf f W cell a b n T && tree cell z a b m U

theorem tree_good {cell : ℕ → ℕ} {a : Tile} {b n T : ℕ} {z : Tree}
    (v : d.verified c f g W = true) (h : d.tree f W cell z a b n T = true) :
    c.tree f g W cell z a b n T = true := by
  induction z generalizing a b n T with
  | close => exact d.got c f g W v h
  | reject => rfl
  | fresh t z ih =>
    rw [tree] at h
    exact ih h
  | split z ih =>
    rw [tree] at h
    rw [Source.tree]
    exact ofAll (fun k hk => ih k (all_true h k hk))
  | sparse m U I z ih =>
    rw [tree,Bool.and_eq_true] at h
    rw [Source.tree,Bool.and_eq_true]
    exact ⟨d.got c f g W v h.1,ih h.2⟩

def step (a : Lanes.Group) : Instruction → Bool
  | .tree z => d.tree f W a.cell z a.tile a.b a.n a.T
  | .prune .. => d.leaf f W a.cell a.tile a.b a.n a.T
  | _ => true

theorem step_good {a : Lanes.Group} {z : Instruction}
    (v : d.verified c f g W = true) (h : d.step f W a z = true) :
    c.step f g W a z = true := by
  cases z with
  | tree => exact d.tree_good c f g W v h
  | use => rfl
  | halves => rfl
  | prune => exact d.got c f g W v h

variable (p : Program)
def check := c.certified && d.verified c f p.grid p.W &&
  every (fun i => d.step f p.W (p.data i) (p.steps i)) p.count && p.check f

theorem sound (h : d.check c f p = true) : c.check f p = true := by
  simp only [check,Source.check,Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1,ofAll (fun i hi =>
    d.step_good c f p.grid p.W h.1.1.2 (all_true h.1.2 i hi))⟩,h.2⟩
end Cache
end
end T31.Axes
