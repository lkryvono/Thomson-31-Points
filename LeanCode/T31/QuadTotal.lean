module
public import T31.QuadGeom
public import T31.QuadNonedge

@[expose] public section
noncomputable section
namespace T31.Quad
open Finset Face CaseGeometry CaseGeometry.Faceted Corners
open scoped RealInnerProductSpace
set_option maxHeartbeats 600000
variable {Y : Config} {A : Faceted Y}
def pay (Y : Config) (w : Label → ℝ) (W : Label → Label → ℝ) : Cost :=
  fun i j k => qp.R (chord Y j k) - W j k * corner Y j k i / 2 + w i * ang Y i j k

theorem pay_sym (w : Label → ℝ) {W : Label → Label → ℝ}
    (sym : ∀ i j, W i j = W j i) : Corners.Symm (pay Y w W) := by
  intro i j k
  unfold pay ang product corner
  rw [sym j k,chord_rev Y j k,real_inner_comm (Y j) (Y k),angle_swap]
  ring

theorem total_pay (g : Geometry A) (w : Label → ℝ) (W : Label → Label → ℝ)
    (wn : ∀ j k, A.Edge j k → 0 ≤ W j k) :
    base + (∑ t ∈ A.tiles, bill (pay Y w W) A t) ≤ energy Y + (∑ i, w i) * (2 * Real.pi) := by
  rw [← weighted A g w,collect_tiles _ A g,collect_tiles _ A g]
  let r (i j k : Label) := qp.R (chord Y j k) - W j k * corner Y j k i / 2
  have bound : ∑ e ∈ A.edges, ∑ i ∈ A.common e.1 e.2, r i e.1 e.2 ≤
      ∑ e ∈ A.edges, 2 * qp.R (chord Y e.1 e.2) := by
    refine sum_le_sum fun e he => ?_
    have ed := ((edge_mem A e).mp he).2
    obtain ⟨i,l,il,t⟩ := card_eq_two.mp (A.two_incident g.admiss (by norm_num) g.cap g.facial _ _ ed)
    change A.common e.1 e.2 = {i,l} at t
    have face (z) (hz : z ∈ A.common e.1 e.2) : {e.1,e.2,z} ∈ A.tiles :=
      g.facial (triangle_in_faces A.mask_sym ((A.incident_labels ..).mp hz))
    have s := (turn_sign g.admiss g.cap A il (face i (by rw [t];simp)) (face l (by rw [t];simp))).1
    rw [t,sum_pair il]
    unfold r
    linarith only [mul_nonneg (wn _ _ ed) s]
  simp only [pay,sum_add_distrib]
  rw [← add_assoc]
  exact add_le_add (le_trans (add_le_add le_rfl bound) (residual g)) le_rfl

def mark (i j k : Label) := k = i ∨ k = j
instance (i j k : Label) : Decidable (mark i j k) := by unfold mark; infer_instance

def coeff (i j k : Label) := rd qp.q + if mark i j k then -rd qp.nu else 0
theorem sum_coeff {i j : Label} (ij : i ≠ j) : (∑ k, coeff i j k) = 31 * rd qp.q - 2*rd qp.nu := by
  have eq (k : Label) : (if mark i j k then -rd qp.nu else 0) =
      (if k=i then -rd qp.nu else 0) + (if k=j then -rd qp.nu else 0) := by
    by_cases h : k=i
    · simp [mark,h,ij]
    · simp [mark,h]
  simp only [coeff,eq,sum_add_distrib]
  simp [Label]
  ring
variable {i j : Label} (R : A.FourRing i j)
def rimEdge (x y : Label) := (x,y) ∈ R.rim ∨ (y,x) ∈ R.rim
instance (x y : Label) : Decidable (rimEdge R x y) := by unfold rimEdge;infer_instance

def wt (x y : Label) := if mark i j x ∨ mark i j y then 0 else
    if rimEdge R x y then (pick (chord Y x y)).rim.val (chord Y x y)
    else (pick (chord Y x y)).outer.val (chord Y x y)
def billR := bill (pay Y (coeff i j) (wt R)) A
theorem sym_wt (x y : Label) : wt R x y = wt R y x := by
  simp only [wt,rimEdge,chord_rev Y x y,or_comm]
theorem pos_wt (g : Geometry A) (x y : Label) (e : A.Edge x y) : 0 ≤ wt R x y := by
  have a := (pick_good (in_range g e)).2
  unfold wt
  split
  · exact le_rfl
  · split
    · exact a.2.2
    · exact a.2.1
theorem bill_upper (g : Geometry A) :
    base + ∑ t ∈ A.tiles, billR R t ≤ energy Y + (31 * rd qp.q - 2*rd qp.nu) * (2*Real.pi) := by
  rw [← sum_coeff R.ij.ne]
  exact total_pay g _ _ (pos_wt R g)
theorem bill_tile {x y z : Label} (ht : {x,y,z} ∈ A.tiles) :
    billR R {x,y,z} = pay Y (coeff i j) (wt R) x y z + pay Y (coeff i j) (wt R) y z x +
      pay Y (coeff i j) (wt R) z x y := at_tile _ _ (pay_sym _ (sym_wt R)) ht
end T31.Quad

-- The local theorem audit includes private lemmas.
