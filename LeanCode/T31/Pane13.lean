module
public import T31.Box13
@[expose] public section
noncomputable section
namespace G16.Pane
open G16.Speed G16.Box

structure Colour where
  U : Nat
  B : Nat
  D : Nat
  O0 : Nat
  O1 : Nat
  n : Nat
  m : Nat
  r : Nat
  start : Nat
structure Sheet where
  grid : Grid
  length : Nat
  colour : Nat → Colour
/-- Each column is six consecutive ordered pairs, low byte first in b.
The two disjoint ranges of the first side share all invoice entries. -/
structure Frame where
  base : Nat
  shift : Nat
  f : Nat
  x : Nat
  y : Nat
  z : Nat
  refs : Nat
  bill : Nat

def Frame.geo (v : Frame) (s : Sheet) : G.Geometry :=
  ⟨s.grid.N,s.grid.W,0,v.f,v.x,v.y,v.z⟩
def Frame.bet (v : Frame) (c : Colour) :=
  Nat.land (Nat.shiftRight v.bill (576*c.start)) (G.mask (576*c.n))
def Frame.rim (v : Frame) (c : Colour) := bif Nat.beq v.shift 0 then c.O0 else c.O1
def Frame.spec (v : Frame) (c : Colour) : Gate.Spec :=
  ⟨c.U,c.B,c.D,v.rim c,c.n,c.m,c.r,0,0,0⟩
abbrev Inputs := Nat → Nat
def block (v : Inputs) (t : Nat) := field (v (t/8)) 186624 (t%8)
def Frame.line (v : Frame) (s : Sheet) (w : Inputs) (i : Nat) : Gate.Row :=
  ⟨field (block w i) 93312 0,field (block w i) 93312 1,v.bet (s.colour i)⟩
def Frame.check (v : Frame) (s : Sheet) (w : Inputs) :=
  Lanes.every (fun i =>
    let c := s.colour i
    let x := v.line s w i
    G.narrow (6*c.n) x.X &&
      Star.ready ((v.spec c).page (v.geo s) x)) s.length
def Frame.Paid (v : Frame) (s : Sheet) := ∃ w, v.check s w = true
abbrev Book := Nat → Frame
def Done (s : Sheet) (b : Book) (l u : Nat) := ∀ j, l≤j → j<u → (b j).Paid s
def combine (m : Nat) (a b : Book) : Book :=
  fun i => bif Nat.blt i m then a i else b i
theorem one {s : Sheet} {v : Frame} (i k : Nat) (h : v.Paid s) :
    Done s (fun _ => v) i k := fun _ _ _ => h
theorem connect {s : Sheet} {a b : Book} {l u : Nat} (m : Nat) (x : Done s a l m)
    (y : Done s b m u) : Done s (combine m a b) l u := by
  intro i h t
  unfold combine
  cases e : Nat.blt i m
  · have g : m ≤ i := by
      by_cases z : i<m
      · have := Nat.blt_eq.mpr z
        simp [e] at this
      · omega
    exact y _ g t
  · exact x _ h (Nat.blt_eq.mp e)
end G16.Pane
end
