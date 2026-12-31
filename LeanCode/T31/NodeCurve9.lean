module
public import T31.NodeBlock9
public import T31.JetFixed
public import T31.JetRegular
public import T31.LaneBranch
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Slab (d : Data) (k : ℕ) (X : Segment) : Prop where
  valid : X.Valid
  index : k < d.k-1
  low : knot d k ≤ X.lo
  high : X.hi ≤ endVal d k

theorem Slab.interp {d : Data} {k dr : ℕ} {X : Segment} (h : Slab d k X)
    (kn : knots d = true) {x : ℝ} (p : X.inside x) :
    fees d dr x = sample (jetForm d dr k) x := by
  obtain ⟨_,q⟩ := piece_mem kn h.index ⟨h.low.trans p.1,p.2.trans h.high⟩
  exact sample_eq kn q _

def curvature (X : Segment) (u : ℝ) := (8*u)/(X.hi-X.lo)^2

theorem recover {X : Segment} (v : X.Valid) (u : ℝ) : X.fee (curvature X u) = u := by
  have p := (sub_pos.mpr v.2.1).ne'
  unfold curvature Segment.fee
  field_simp

theorem fee_ok {X : Segment} (v : X.Valid) {u c : ℝ} (h : X.fee c ≤ u) :
    c ≤ curvature X u := by
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr v.2.1))).mpr
  unfold Segment.fee at h
  linarith

def AxisPaid (d : Data) (f i j n k : ℕ) (X Y Z : Segment) (u : ℝ) :=
  Slab d k X ∧ 0 ≤ u ∧ ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    Triangle x y z ∧
    X.fee (charge (jetForm d (dir d f i) k) (fees d (dir d f j) y) (fees d (dir d f n) z)
      (weight d f i) (weight d f j) (weight d f n) x y z) ≤ u

variable {d : Data} {f i j n k : ℕ} {X Y Z : Segment} {u : ℝ}

theorem axis_paid (kn : knots d = true) (p : AxisPaid d f i j n k X Y Z u)
    {y z : ℝ} (hy : Y.inside y) (hz : Z.inside z) :
    Upper X (billLine (fees d (dir d f i)) (fees d (dir d f j) y) (fees d (dir d f n) z)
      (weight d f i) (weight d f j) (weight d f n) y z) (curvature X u) := by
  refine ⟨combined (jetForm d (dir d f i) k) (fees d (dir d f j) y) (fees d (dir d f n) z)
      (weight d f i) (weight d f j) (weight d f n) y z,?_⟩
  intro x hx
  obtain ⟨g,b⟩ := p.2.2 x y z hx hy hz
  refine ⟨?_,combined_at _ _ _ _ _ (jet_regular _ _ _ g.start g.stop) g,?_⟩
  · rw [combined_value,billLine,(p.1.interp kn hx : fees d (dir d f i) x = _)]
  rw [combined_dd]
  exact fee_ok p.1.valid b

theorem one_charge {k' k'' : ℕ} {v w : ℝ} (kn : knots d = true)
    (a : AxisPaid d f 0 1 2 k X Y Z u) (b : AxisPaid d f 1 2 0 k' Y Z X v)
    (c : AxisPaid d f 2 0 1 k'' Z X Y w) :
    Charge X Y Z (billP d f) u v w := by
  have A := a.1.valid
  have B := b.1.valid
  have C := c.1.valid
  have nn (I : Segment) (r : ℝ) (h : 0 ≤ r) : 0 ≤ curvature I r := by
    unfold curvature
    positivity
  refine ⟨⟨A,B,C⟩,_,_,_,nn X u a.2.1,nn Y v b.2.1,nn Z w c.2.1,?_,
    (recover A u).le,(recover B v).le,(recover C w).le⟩
  refine ⟨fun _ _ y z => axis_paid kn a y z,?_,?_⟩
  · intro x z hx hz
    have r := axis_paid kn b hz hx
    convert r using 1
    funext y
    unfold billP billLine Form.bill
    ring
  intro x y hx hy
  have r := axis_paid kn c hx hy
  convert r using 1
  funext z
  unfold billP billLine Form.bill
  ring

end
end T31.Node
