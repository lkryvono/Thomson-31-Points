module
public import T31.Width16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Interval Branch Δ Δ_rot Jet)
noncomputable section

structure Block where
  cell : ℕ
  a : Side

structure Bound (x : Block) (i : Branch) (X : Interval) : Prop where
  tube : Tube x.cell x.a i X
  length : Extent x.a X

structure Slab where
  x : Block
  y : Block
  z : Block
  d : ℕ
  u : ℕ
  wb : ℕ
  wd : ℕ
  L : ℕ

namespace Slab
variable (s : Slab)
def G := grams s.x.a s.y.a s.z.a
def term (x y z : Block) :=
  K x.cell y.cell z.cell x.a y.a z.a s.G.inv s.d s.u s.wb s.wd
def p := s.term s.x s.y s.z
def q := s.term s.y s.z s.x
def r := s.term s.z s.x s.y
def geometry :=
  (s.G.ok && roots s.G.i s.d s.u && Nat.blt 0 s.d) &&
  (s.p.ok && s.q.ok && s.r.ok) &&
  Nat.ble (total (loss s.x.a s.p) (loss s.y.a s.q) (loss s.z.a s.r)) s.L

variable {X Y Z : Interval} {i j k : Branch}
theorem geom_sound (x : Bound s.x i X) (y : Bound s.y j Y) (z : Bound s.z k Z)
    (ok : s.geometry = true) :
    Face.P16.Axis i j k X Y Z (v s.wb) (v s.wd) (v s.p.code) ∧
    Face.P16.Axis j k i Y Z X (v s.wb) (v s.wd) (v s.q.code) ∧
    Face.P16.Axis k i j Z X Y (v s.wb) (v s.wd) (v s.r.code) ∧
    (X.err (v s.p.code) + Y.err (v s.q.code) + Z.err (v s.r.code))*Face.P16.S ≤ (s.L:ℝ) := by
  simp only [geometry,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨e,g⟩,h⟩,⟨a,b⟩,c⟩,l⟩ := ok
  have f : Grams X Y Z s.G.inv s.d s.u := by
    intro r hr t ht w hw
    have d := (x.tube.good r hr).grams (y.tube.good t ht) (z.tube.good w hw)
    have E := roots_sound (g:=s.G) d e g
    exact ⟨⟨E.1,h,E.2⟩,d.inv⟩
  exact ⟨axis_sound x.tube y.tube z.tube f a,axis_sound y.tube z.tube x.tube f.rot b,
    axis_sound z.tube x.tube y.tube f.rot.rot c,
    total_sound x.length y.length z.length s.p s.q s.r l⟩

end Slab
end
end T31.Fix
