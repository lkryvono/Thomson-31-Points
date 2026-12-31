module
public import T31.RowBill
public import T31.LaneNormalize
public import T31.LaneSlack

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def curveR (n : ℕ) := ((n:ℝ)-10*bulk)/2^46
def jumpR (n : ℕ) := (n:ℝ)/2^46
def offsetCube (F : Cube) : Cube := fun x y z => (off:ℝ)-scale*F x y z

theorem curveR_paid {n r i : ℕ} {p : TP} (h : n ≤ pushed p r i) : curveR n ≤ curveFee p r i := by
  change n ≤ 10*bulk + charged p r i *2^46 at h
  have t := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at t
  unfold curveFee curveR
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2^46)).mpr
  linarith

theorem jumpR_paid {x y z r : ℕ} {p : TP} (h : x+y+z ≤ charged p r 3 *2^46) :
    jumpR x+jumpR y+jumpR z ≤ curveFee p r 3 := by
  have t := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at t
  unfold jumpR curveFee
  rw [← add_div,← add_div,div_le_iff₀ (by positivity : (0:ℝ)<2^46)]
  linarith only [t]

def Strip (F : ℝ → ℝ) (l h : ℝ) (k j : ℕ) :=
  ∃ C : ℝ, ∃ s J, SpanData F l h C (jumpR j) s J ∧ scale*(h-l)^2*C/2 ≤ curveR k

theorem Strip.paid {F : ℝ → ℝ} {l h : ℝ} {k j r i : ℕ} {p : TP}
    (a : Strip F l h k j) (c : k ≤ pushed p r i) :
    MeshLine (fun t => (off:ℝ)-scale*F t) (curveFee p r i) (jumpR j) := by
  obtain ⟨C,s,J,b,u⟩ := a
  exact b.mesh _ (u.trans (curveR_paid c))

def knotFee (d : Data) (g : Row) (ep : EP) (r i : ℕ) :=
  jumpsN (Slice g r) ep i (d.k-1)

structure Strips (F : Cube) (l h : Fin 3 → ℝ) (d : Data) (n r : ℕ) (g : SGrid) (ep : EP)
    (a b c : Slots) : Prop where
  x : ∀ y z : ℝ, inside y → inside z →
    Strip (fun t => F t y z) (l 0) (h 0) (axisCost d n r g.a 0 1 2 a b c) (knotFee d g.a ep r 0)
  y : ∀ x z : ℝ, inside x → inside z →
    Strip (fun t => F x t z) (l 1) (h 1) (axisCost d n r g.b 1 2 0 b c a) (knotFee d g.b ep r 1)
  z : ∀ x y : ℝ, inside x → inside y →
    Strip (fun t => F x y t) (l 2) (h 2) (axisCost d n r g.c 2 0 1 c a b) (knotFee d g.c ep r 2)

theorem Strips.paid {F : Cube} {l h : Fin 3 → ℝ} {d : Data} {n r : ℕ} {g : SGrid} {ep : EP}
    {a b c : Slots} {p : TP} {u v w : ℝ} (t : Strips F l h d n r g ep a b c)
    (pu : inside u) (pv : inside v) (pw : inside w)
    (s : jumpsTotal d g ep r ≤ charged p r 3 * 2^46)
    (x : axisCost d n r g.a 0 1 2 a b c ≤ pushed p r 0)
    (y : axisCost d n r g.b 1 2 0 b c a ≤ pushed p r 1)
    (z : axisCost d n r g.c 2 0 1 c a b ≤ pushed p r 2) :
    Lines (offsetCube F) u v w (curveFee p r 0) (curveFee p r 1) (curveFee p r 2) (curveFee p r 3) := by
  unfold jumpsTotal at s
  exact lines_of_mesh pu pv pw (jumpR_paid s)
    (fun _ _ a b => (t.x _ _ a b).paid x) (fun _ _ a b => (t.y _ _ a b).paid y)
    (fun _ _ a b => (t.z _ _ a b).paid z)

end
end T31.One.Lane.Block
