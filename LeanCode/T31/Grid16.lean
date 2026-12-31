module
public import T31.Tree16
public import T31.Full16
public import T31.Sort16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed
noncomputable section

structure Grid where
  size : ℕ
  ends : ℕ

namespace Grid
variable (g : Grid)
def addr (i : ℕ) := at64 g.ends i
def point (i : ℕ) := Fix.v (g.addr i)
/-- Branch selection is left-continuous. The first interval includes its lower endpoint. -/
def piece (i : ℕ) := {r : ℝ | (g.point i ≤ r ∧ (i=0 ∨ g.point i < r)) ∧ r ≤ g.point (i+1)}
def ok :=
  Nat.blt 0 g.size && Nat.ble (g.addr 0) 288230381341711744 &&
    Nat.ble 288230386774711744 (g.addr g.size)

theorem covered (z : g.ok = true) {r : ℝ} (h : r ∈ Set.Icc (0.519:ℝ) 1.0623) :
    ∃ i<g.size, r ∈ g.piece i := by
  simp only [ok,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at z
  have l : g.point 0 ≤ r := (Fix.mono z.1.2).trans
    ((by norm_num [Fix.v,Fix.sc,C] : Fix.v 288230381341711744 ≤ 0.519).trans h.1)
  have u : r ≤ g.point g.size := h.2.trans
    ((by norm_num [Fix.v,Fix.sc,C] : 1.0623 ≤ Fix.v 288230386774711744).trans (Fix.mono z.2))
  suffices ∀ m : ℕ, 0<m → r ≤ g.point m → ∃ i<m, r ∈ g.piece i from this _ z.1.1 u
  intro m
  induction m with
  | zero => intro;omega
  | succ m ih =>
    intro _ a
    by_cases b : m=0
    · exact ⟨m,by omega,⟨by rw [b];exact l,Or.inl b⟩,a⟩
    rcases lt_or_ge (g.point m) r with q|q
    · exact ⟨m,by omega,⟨q.le,Or.inr q⟩,a⟩
    obtain ⟨i,p,e⟩ := ih (by omega) q
    exact ⟨i,by omega,e⟩

def binds (a : Tile) (j i : ℕ) :=
  Nat.ble (at64 (pos a.N j 0) 0) (g.addr i) &&
    Nat.ble (g.addr (Nat.add i 1)) (at64 (pos a.N j 2) 0)
theorem subset {a : Tile} {j i : ℕ} (h : g.binds a j i = true) :
    g.piece i ⊆ span a.N 8 j := by
  simp only [binds,Bool.and_eq_true,Nat.ble_eq] at h
  intro r p
  exact ⟨(Fix.mono h.1).trans p.1.1,p.2.trans (Fix.mono h.2)⟩

def region (i j k : ℕ) : Region := fun a => g.piece (if a=0 then i else if a=1 then j else k)
end Grid

structure Family where
  W : ℕ
  T : ℕ
  grid : Grid
  roots : ℕ → ℕ → ℕ → Tile
  trees : ℕ → ℕ → ℕ → Tree

namespace Family
variable (a : Family)
def closed (f : Bool) (i j k : ℕ) :=
  let t := a.roots i j k
  a.grid.binds t 0 i && a.grid.binds t 1 j && a.grid.binds t 2 k &&
    (a.trees i j k).check f a.W t 8 (size f) a.T
def check (f : Bool) :=
  let m := a.grid.size
  a.grid.ok && keys f (size f) a.T &&
    every (fun i => every (fun j => every (a.closed f i j) m) m) m
def inputs (s : Scheme) (f : Bool) :=
  ∀ i<a.grid.size, ∀ j<a.grid.size, ∀ k<a.grid.size,
    (a.trees i j k).inputs s f a.W (a.grid.region i j k) (a.roots i j k) 8 (size f) a.T

variable {s : Scheme} {f : Bool}
theorem at_point (q : a.inputs s f) (z : a.check f = true)
    {r u v : ℝ} (d : Face.P16.Domain r u v) (l : ℕ) (hl : l<size f) :
    s.proves f (row a.T l) r u v := by
  simp only [check,Bool.and_eq_true] at z
  obtain ⟨i,hi,x⟩ := a.grid.covered z.1.1 d.1
  obtain ⟨j,hj,y⟩ := a.grid.covered z.1.1 d.2.1
  obtain ⟨k,hk,w⟩ := a.grid.covered z.1.1 d.2.2.1
  have h := all_true (all_true (all_true z.2 i hi) j hj) k hk
  simp only [closed,Bool.and_eq_true] at h
  have t := Tree.sound (q i hi j hj k hk) h.2
  exact t l hl r x u y v w d ⟨a.grid.subset h.1.1.1 x,a.grid.subset h.1.1.2 y,a.grid.subset h.1.2 w⟩

theorem has_keys (z : a.check f = true) : keys f (size f) a.T = true := by
  simp only [check,Bool.and_eq_true] at z
  exact z.1.2
end Family
end
end T31.Lanes
