module
public import T31.Pure13
public import T31.Same16
public import T31.Pin13
public import T31.Sprint13
public import T31.Radix13

@[expose] public section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace G16
noncomputable section

def Speed.G.Geometry.concrete (g : Speed.G.Geometry) : _root_.Speed.G.Geometry :=
  ⟨g.N,g.W,g.hints,g.f,g.x,g.y,g.z⟩
def Core.Roof.concrete (r : Core.Roof) : T31.Sorted.Roof :=
  ⟨r.geom.concrete,r.P,r.n,r.size,r.cells,r.slot,r.first,r.next,r.last⟩
def Star.Page.concrete (a : Star.Page) : T31.Words.Page :=
  ⟨a.geom.concrete,a.U,a.B,a.C,a.O,a.S,a.T,a.L,a.R,a.X,a.n,a.m,a.r⟩

theorem Core.Roof.prepared_eq (r : Core.Roof) : r.prepared = r.concrete.prepared := by
  simp only [prepared,axes,every_eq]
  rfl
theorem Core.Roof.fast_eq (r : Core.Roof) (i : ℕ) :
    r.fast i = r.concrete.fast i := by
  simp only [fast,Fix.G13.verify,Fix.G13.Row.check,Fix.acode,G16.angle_eq]
  rfl
theorem Core.Roof.chunk_eq (r : Core.Roof) (k n : ℕ) :
    r.chunk k n = r.concrete.group k n := by
  simp only [chunk,Core.Roof.fast_eq,every_eq,T31.Sorted.Roof.fast_eq]
  rfl

theorem env_eq : Speed.G.env = _root_.Speed.G.env := by
  funext a b c n
  induction n with
  | zero => rfl
  | succ n ih => rw [Speed.G.env, _root_.Speed.G.env,ih];rfl
theorem spread_eq : Star.spread = T31.Sprint.spread := by
  funext a n
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.add (Nat.mul (Speed.G.get a n) (Speed.G.ones 162)) (Nat.shiftLeft (Star.spread a n) 15552) = _
    exact congrArg (fun x => Nat.add (Nat.mul (Speed.G.get a n) (Speed.G.ones 162)) (Nat.shiftLeft x 15552)) ih
theorem test_eq (g : Speed.G.Geometry) (U O L R X n : ℕ) :
    Star.test g U O L R X n = T31.Sprint.test g.concrete U O L R X n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Star.test,T31.Sprint.test,spread_eq,ih];rfl
theorem ready_eq (p : Star.Page) : Star.ready p = p.concrete.passes := by
  rw [← T31.Sprint.same]
  simp only [Star.ready,env_eq,test_eq]
  rfl
end
end G16

-- The local theorem audit includes private lemmas.
