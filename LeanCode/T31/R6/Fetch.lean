module
public import T31.R6.Ready
public import T31.R6.Slices

@[expose] public section
namespace T31.Rims
open Wide Face Speed CAP Outer
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Each batch proves a subrange of a single bank. -/
def batch (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => batch f start m && f (Nat.add start m)
def Walk (f : ℕ → Bool) (a b : ℕ) := ∀ j, a ≤ j → j < b → f j = true
theorem batch_ok {f : ℕ → Bool} {a n : ℕ} (h : batch f a n = true) : Walk f a (a+n) := by
  intro j u v
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    by_cases q : j=a+n
    · subst j;exact h.2
    exact ih h.1 (by omega)
theorem Walk.join {f : ℕ → Bool} {a b c : ℕ} (x : Walk f a b) (y : Walk f b c) :
    Walk f a c := fun j u v => if h : j < b then x j u h else y j (le_of_not_gt h) v

structure Atom where
  z : ℕ
  pt : Key
structure Span where
  i : ℕ
  j : ℕ
  cell : ℕ
  cuts : List ℤ
structure Tip where
  i : ℕ
  j : ℕ
  k : ℕ
  d : ℕ
  u : ℕ
  loss : ℕ

namespace Atom
open Plan
variable (a : Atom)
def loc := at64 a.pt.i 0
def row := num a.loc
def entry (i : ℕ) := num (at64 a.pt.i i)
def input : Knot := ⟨a.row,a.entry 1,a.entry 2,a.entry 4,a.entry 5⟩
def equal (u v : Key) := Nat.beq u.a v.a && Nat.beq u.b v.b && Nat.beq u.c v.c
def pass (D : Plan) :=
  ((decide (5000000000 ≤ a.row ∧ a.row ≤ 11000000000) && D.t.endpoint D.L a.z a.input) &&
   D.knot a.z a.pt) && equal a.pt (Fast.key D.p a.pt.i a.pt.R)
end Atom

structure Bank where
  a : ℕ → Atom
  na : ℕ
  b : ℕ → Span
  nb : ℕ
  t : ℕ → Tip
  nt : ℕ

namespace Bank
variable (B : Bank)
def left (b : Span) := B.a b.i
def right (b : Span) := B.a b.j
def zone (b : Span) := (B.left b).z
def x (b : Span) := (B.left b).row
def y (b : Span) := (B.right b).row
def band (b : Span) : Band :=
  let f := fun j => Plan.num (at64 b.cell j)
  ⟨B.x b,B.y b,f 0,f 1,f 2,f 3,f 4,f 5,f 6,f 9,f 10,f 11⟩
def rail (D : Plan) (b : Span) :=
  ((Nat.blt b.i B.na && Nat.blt b.j B.na && Nat.beq (B.zone b) (B.right b).z &&
   decide (B.x b < B.y b)) && D.t.multi D.L (B.zone b) (B.band b) b.cuts) &&
   D.bend (B.zone b) (B.x b) (B.y b) (Plan.num (at64 b.cell 7))
def probe (D : Plan) (t : Tip) :=
  (Nat.blt t.i B.na && Nat.blt t.j B.na && Nat.blt t.k B.na) &&
  Fast.check D.w D.p.book.fee (B.a t.i).pt (B.a t.j).pt (B.a t.k).pt t.d t.u t.loss
def pickup (D : Plan) (i : ℕ) := (B.a i).pass D
def line (D : Plan) (i : ℕ) := B.rail D (B.b i)
def point (D : Plan) (i : ℕ) := B.probe D (B.t i)
structure Valid (D : Plan) : Prop where
  atom : Walk (B.pickup D) 0 B.na
  span : Walk (B.line D) 0 B.nb
  tip : Walk (B.point D) 0 B.nt
end Bank
end T31.Rims
