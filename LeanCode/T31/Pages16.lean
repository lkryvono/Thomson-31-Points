module
public import T31.RouteParent16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Trial
open Lanes Axes Speed Face
noncomputable section

/-- A page has a local segment cache, terminals and links to earlier nodes.
A master book supplies the common grid, program of root IDs and table. -/
structure Book where
  grid : Grid
  W : ℕ
  T : ℕ
  count : ℕ
  page : ℕ → Tape
  mask : ℕ → ℕ → ℕ
  start : ℕ → ℕ → ℕ → ℕ × ℕ

namespace Tape
variable (d : Tape) (s : Axes.Source) (m : ℕ → ℕ)
def pass :=
  every (d.rail s) d.dim && every d.lookup d.count && every d.above d.count &&
  every d.geometry d.count && every (d.charge m) d.count && every d.labels d.count &&
  every d.costs d.count

theorem all_iff {p : ℕ → Bool} {n : ℕ} : All p 0 n ↔ every p n = true := by
  simp only [All,Nat.zero_add]
theorem paid_iff (c : s.certified = true) : d.Paid s m ↔ d.pass s m = true := by
  simp only [pass,Bool.and_eq_true]
  constructor
  · intro h
    exact ⟨⟨⟨⟨⟨⟨all_iff.mp h.rows,all_iff.mp h.read⟩,all_iff.mp h.parent⟩,
      all_iff.mp h.vtx⟩,all_iff.mp h.err⟩,all_iff.mp h.wt⟩,all_iff.mp h.pay⟩
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,u⟩,v⟩,e⟩,x⟩,y⟩
    exact ⟨c,all_iff.mpr a,all_iff.mpr b,all_iff.mpr u,all_iff.mpr v,
      all_iff.mpr e,all_iff.mpr x,all_iff.mpr y⟩
end Tape

namespace Book
variable (a : Book) (s : Axes.Source) (f : Bool)
def piece (i : ℕ) := {a.page i with g := a.grid,W := a.W,f := f}
def entry (p : ℕ) := (a.piece f p).pass s (a.mask p)

def root (i j k : ℕ) :=
  let u := a.start i j k
  let d := a.piece f u.1
  let x := (d.atId u.2).coord
  Nat.blt u.1 a.count && d.gridOK u.2 (size f) a.T x &&
    Nat.beq (at64 x 0) i && Nat.beq (at64 x 1) j && Nat.beq (at64 x 2) k

def check :=
  let n := a.grid.size
  s.certified && a.grid.ok && keys f (size f) a.T && every (a.entry s f) a.count &&
  every (fun i => every (fun j => every (a.root f i j) n) n) n

variable {s f}
theorem has_keys (z : a.check s f = true) : keys f (size f) a.T = true := by
  simp only [check,Bool.and_eq_true] at z
  exact z.1.1.2

theorem all (z : a.check s f = true) {r u v : ℝ} (p : P16.Domain r u v)
    (l : ℕ) (hl : l<size f) : (s.schema f a.W).proves f (row a.T l) r u v := by
  simp only [check,Bool.and_eq_true] at z
  have ok := z.1.1.1.2
  obtain ⟨i,hi,x⟩ := a.grid.covered ok p.1
  obtain ⟨j,hj,y⟩ := a.grid.covered ok p.2.1
  obtain ⟨k,hk,w⟩ := a.grid.covered ok p.2.2.1
  have h := all_true (all_true (all_true z.2 i hi) j hj) k hk
  simp only [root,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨q,g⟩,e1⟩,e2⟩,e3⟩ := h
  let addr := (a.start i j k).1
  have paid := ((a.piece f addr).paid_iff s (a.mask addr) z.1.1.1.1).mpr
    (all_true z.1.2 addr q)
  have goal := paid.gives g
  unfold Tape.owns at goal
  rw [e1,e2,e3] at goal
  exact goal l hl _ x _ y _ w p
end Book
end
end T31.Trial
