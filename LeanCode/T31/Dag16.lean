module
public import T31.Move16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed Face
noncomputable section

/-- A reference can point into an arbitrary contiguous slice of an earlier group.
Each reference checks its own permutation of positions, regimes and labels. -/
structure Ref where
  id : ℕ
  offset : ℕ
  perm : Group.Perm

abbrev Store := ℕ → Group

def Ref.test (u : Ref) (d : Store) (i : ℕ) (a : Group) :=
  Nat.blt u.id i && a.link (d u.id) u.offset u.perm

variable {s : Scheme} {f : Bool} {W i : ℕ} {a : Group} {g : Grid} {d : Store}
theorem Ref.valid {u : Ref} (uniform : Uniform s) (h : u.test d i a = true)
    (earlier : ∀ j < i, (d j).valid g s f) : a.valid g s f := by
  rw [Ref.test,Bool.and_eq_true,Nat.blt_eq] at h
  exact a.sound _ g uniform (earlier _ h.1) _ h.2

inductive Instruction where
  | tree (z : Tree)
  | use (u : Ref)
  | halves (links : ℕ → Ref)
  | prune (m U I : ℕ) (u : Ref)

def Instruction.test (f : Bool) (W : ℕ) (d : Store) (i : ℕ) (a : Group) : Instruction → Bool
  | .tree z => z.check f W a.tile a.b a.n a.T
  | .use u => u.test d i a
  | .halves links => Nat.beq a.b 8 && every (fun k => (links k).test d i {a with b := k}) 8
  | .prune m U I u => basics f W a.tile a.b a.n a.T &&
      routeOK a.n a.T (verdict f W a.tile a.b a.n a.T) m U I && u.test d i {a with n := m, T := U}

def Instruction.inputs (s : Scheme) (f : Bool) (W : ℕ) (g : Grid) (a : Group) : Instruction → Prop
  | .tree z => z.inputs s f W (a.region g) a.tile a.b a.n a.T
  | .prune .. => Rows s f W a.tile a.b a.n a.T (a.region g)
  | _ => True

theorem Instruction.sound {c : Instruction} (u : Uniform s)
    (h : c.test f W d i a = true) (t : c.inputs s f W g a)
    (prev : ∀ j < i, (d j).valid g s f) : a.valid g s f := by
  cases c with
  | tree z => exact Tree.sound t h
  | use e => exact Ref.valid (u:=e) u h prev
  | halves links =>
    rw [Instruction.test,Bool.and_eq_true,Nat.beq_eq] at h
    unfold Group.valid
    rw [h.1]
    exact covers.split (fun k hk => Ref.valid u (all_true h.2 k hk) prev)
  | prune m U I link =>
    rw [Instruction.test,Bool.and_eq_true,Bool.and_eq_true] at h
    exact covers.reduce t h.1.1 h.1.2 (Ref.valid u h.2 prev)

structure Program where
  data : Store
  steps : ℕ → Instruction
  count : ℕ
  grid : Grid
  W : ℕ
  T : ℕ
  start : ℕ → ℕ → ℕ → ℕ

namespace Program
variable (p : Program)
def entry (f : Bool) (i : ℕ) := (p.steps i).test f p.W p.data i (p.data i)
def inputs (s : Scheme) (f : Bool) := ∀ i<p.count, (p.steps i).inputs s f p.W p.grid (p.data i)
def root (f : Bool) (i j k : ℕ) :=
  let id := p.start i j k
  let a := p.data id
  Nat.blt id p.count && Nat.beq a.n (size f) && Nat.beq a.T p.T &&
    Nat.beq a.b 8 && Nat.beq (a.cell 0) i && Nat.beq (a.cell 1) j && Nat.beq (a.cell 2) k &&
    p.grid.binds a.tile 0 i && p.grid.binds a.tile 1 j && p.grid.binds a.tile 2 k
def check (f : Bool) :=
  let m := p.grid.size
  p.grid.ok && keys f (size f) p.T && every (p.entry f) p.count &&
    every (fun i => every (fun j => every (p.root f i j) m) m) m

theorem run (uni : Uniform s) (inp : p.inputs s f) (z : every (p.entry f) p.count = true)
    (j : ℕ) (hj : j<p.count) : (p.data j).valid p.grid s f := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    exact Instruction.sound uni (all_true z j hj) (inp j hj) (fun i hi => ih i hi (hi.trans hj))

theorem all (uni : Uniform s) (inp : p.inputs s f) (z : p.check f = true)
    {r t v : ℝ} (dom : Face.P16.Domain r t v) (l : ℕ) (hl : l<size f) :
    s.proves f (row p.T l) r t v := by
  simp only [check,Bool.and_eq_true] at z
  obtain ⟨i,hi,x⟩ := p.grid.covered z.1.1.1 dom.1
  obtain ⟨j,hj,y⟩ := p.grid.covered z.1.1.1 dom.2.1
  obtain ⟨k,hk,w⟩ := p.grid.covered z.1.1.1 dom.2.2.1
  have t0 := all_true (all_true (all_true z.2 i hi) j hj) k hk
  simp only [root,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at t0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨id,n⟩,tab⟩,b⟩,e⟩,q⟩,a⟩,u1⟩,u2⟩,u3⟩ := t0
  have m := p.run uni inp z.1.2 _ id
  unfold Group.valid Group.region at m
  rw [tab,n,b] at m
  apply m l hl r _ t _ v _ dom
  · exact ⟨p.grid.subset u1 x,p.grid.subset u2 y,p.grid.subset u3 w⟩
  · dsimp only;rw [e];exact x
  · dsimp only;rw [q];exact y
  · dsimp only;rw [a];exact w

theorem has_keys (z : p.check f = true) : keys f (size f) p.T = true := by
  simp only [check,Bool.and_eq_true] at z
  exact z.1.1.2
end Program
end
end T31.Lanes
