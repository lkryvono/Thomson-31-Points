module
public import T31.Ports16
public import T31.DagRaw16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Lanes
noncomputable section

/-- All data used by the one-dimensional checks. The cuts may refine the
interval to certify a polynomial upper bound, e.g. for a parent interval. -/
structure Source where
  outer : Outer.Table
  L : Radius
  P : Book
  zone : ℕ → ℕ
  parts : ℕ → ℕ → Partition

namespace Source
variable (c : Source) (f : Bool) (g : Grid) (W : ℕ)
def schema := plan c.outer c.L f W c.P
def certified := Outer.verify c.outer.h c.outer.raw
def segment (k : ℕ) (a : Tile) (b j : ℕ) :=
  let q := c.parts (coordInt a.N j (lowerIndex b j)) (coordInt a.N j (upperIndex b j))
  physical c.outer c.L g k (c.zone k) a.N a.D b j q &&
  safe c.P f a.N a.D W b j (c.zone k) q
def checked (cell : ℕ → ℕ) (a : Tile) (b n T : ℕ) :=
  header f a.N W n T && every (fun j => c.segment f g W (cell j) a b j) 3

theorem rows {cell : ℕ → ℕ} {a : Tile} {b n T : ℕ}
    (v : c.certified = true) (h : c.checked f g W cell a b n T = true) :
    Rows (c.schema f W) f W a b n T (fun j => g.piece (cell j)) := by
  intro i hi j hj
  rw [checked,Bool.and_eq_true] at h
  have r := header_ok h.1 j hj i hi
  have z := all_true h.2 j hj
  simp only [segment,Bool.and_eq_true] at z
  have t := linear v z.1 (safe_read z.2 r)
  refine ⟨_,t,?_⟩
  have pr : (c.schema f W).p = (c.outer.c c.L).price := by cases f <;> rfl
  intro x hx _
  exact actual pr z.1 (bind hj r) hx

def tree (cell : ℕ → ℕ) : Tree → Tile → ℕ → ℕ → ℕ → Bool
  | .close,a,b,n,T => c.checked f g W cell a b n T
  | .reject,_,_,_,_ => true
  | .fresh t z,_,_,n,T => tree cell z t 8 n T
  | .split z,a,_,n,T => every (fun k => tree cell (z k) a k n T) 8
  | .sparse m U _ z,a,b,n,T => c.checked f g W cell a b n T && tree cell z a b m U

theorem tree_good {cell : ℕ → ℕ} {a : Tile} {b n T : ℕ} {z : Tree}
    (v : c.certified = true) (h : c.tree f g W cell z a b n T = true) :
    z.inputs (c.schema f W) f W (fun j => g.piece (cell j)) a b n T := by
  induction z generalizing a b n T with
  | close => exact c.rows f g W v h
  | reject => trivial
  | fresh t z ih =>
    rw [tree] at h
    exact ih h
  | split z ih =>
    rw [tree] at h
    rw [Tree.inputs]
    exact fun k hk => ih k (all_true h k hk)
  | sparse m U I z ih =>
    rw [tree,Bool.and_eq_true] at h
    exact ⟨c.rows f g W v h.1,ih h.2⟩

def step (a : Lanes.Group) : Instruction → Bool
  | .tree z => c.tree f g W a.cell z a.tile a.b a.n a.T
  | .prune .. => c.checked f g W a.cell a.tile a.b a.n a.T
  | _ => true

theorem step_good {a : Lanes.Group} {z : Instruction}
    (v : c.certified = true) (h : c.step f g W a z = true) :
    z.inputs (c.schema f W) f W g a := by
  cases z with
  | tree z => exact c.tree_good f g W v h
  | use => trivial
  | halves => trivial
  | prune => exact c.rows f g W v h

variable (p : Program)
def check := c.certified && every (fun i => c.step f p.grid p.W (p.data i) (p.steps i)) p.count &&
  p.check f

theorem good (h : c.check f p = true) :
    p.inputs (c.schema f p.W) f ∧ p.check f = true := by
  simp only [check,Bool.and_eq_true] at h
  exact ⟨fun i hi => c.step_good f p.grid p.W h.1.1 (all_true h.1.2 i hi),h.2⟩

theorem raw_ok (h : c.check false p = true) :
    Search.P.RawOK (P16.valid (c.outer.c c.L).price (wage p.W) (fee c.P)) (prices false p.T) :=
  p.raw_ok (c.good false p h).1 (c.good false p h).2
theorem fold_ok (h : c.check true p = true) :
    ∀ i j k, i<36 → j<36 → k<36 →
      foldValid (c.outer.c c.L).price (wage p.W) (fee c.P) i j k (prices true p.T i j k) :=
  p.fold_ok (c.good true p h).1 (c.good true p h).2

end Source
end
end T31.Axes
