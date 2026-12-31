module
public import T31.Pure13
@[expose] public section
noncomputable section
namespace G16
open Speed

theorem Core.Roof.stitch (r : Core.Roof) (k n m : Nat) (eq : k+n=m)
    (l : r.chunk 0 k = true) (h : r.chunk k n = true) : r.chunk 0 m = true := by
  subst m
  induction n with
  | zero => exact l
  | succ n ih =>
    simp only [chunk,Lanes.every,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,by rw [Nat.zero_add]; exact h.2⟩

namespace Gate
structure Spec where
  U : Nat
  B : Nat
  C : Nat
  O : Nat
  n : Nat
  m : Nat
  r : Nat
  S : Nat
  T : Nat
  price : Nat
structure Row where
  L : Nat
  R : Nat
  X : Nat
def Spec.page (s : Spec) (g : G.Geometry) (w : Row) : Star.Page :=
  ⟨g,s.U,s.B,s.C,s.O,0,0,w.L,w.R,w.X,s.n,s.m,s.r⟩
def Spec.left (s : Spec) (f : Nat) := field s.S 576 f
def Spec.right (s : Spec) (f : Nat) := field s.T 576 f
def Spec.target (s : Spec) (f : Nat) := field s.price (576*s.n) f
def Spec.pay (s : Spec) (w : Row) (f : Nat) :=
  let a := s.left f
  let b := s.right f
  let y := s.target f
  G.narrow 6 a && G.narrow 6 b && G.narrow (6*s.n) y &&
  G.allGE (6*s.n) (w.X + G.H2*G.ones (6*s.n))
    (y + G.replicateRows a 6 s.n + G.replicateRows b 6 s.n)
def Spec.pass (s : Spec) (g : G.Geometry) (w : Row) (d : Nat) :=
  (G.narrow (6*s.n) w.X && Star.ready (s.page g w)) &&
    Lanes.every (s.pay w) d
structure Family where
  N : Nat
  W : Nat
  J : Nat
  K : Nat
  axes : Nat
  count : Nat
  width : Nat
  spec : Nat → Spec
structure Witness where
  hints : Nat
  f : Nat
  x : Nat
  y : Nat
  z : Nat
  P : Nat
  heads : Nat
  cells : Nat
  map : Nat
  row : Nat → Row
def Family.geom (a : Family) (w : Witness) : G.Geometry :=
  ⟨a.N,a.W,w.hints,w.f,w.x,w.y,w.z⟩
def Family.roof (a : Family) (w : Witness) : Core.Roof :=
  ⟨a.geom w,w.P,a.axes,w.heads,field w.cells 344,field w.map 16,
    fun i => i%162,fun i => field a.J 8 (i/162),fun i => field a.K 8 (i/162)⟩
def Family.pay (a : Family) (w : Witness) :=
  Lanes.every (fun i => (a.spec i).pass (a.geom w) (w.row i) a.width) a.count
def Family.Passed (a : Family) : Prop :=
  ∃ w, (a.roof w).prepared = true ∧ (a.roof w).chunk 0 972 = true ∧ a.pay w = true
end Gate
end G16
end
