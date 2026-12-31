module
public import T31.ChordCurvature

@[expose] public section

/-! P10 in chord coordinates. The three closed intervals may have
different lengths. Bounds extend over all corners of the cell. -/
namespace T31.Face
noncomputable section

structure Interval where
  a : ℝ
  b : ℝ
  lt : a < b

namespace Interval
def pts (I : Interval) := Set.Icc I.a I.b
def tip (I : Interval) (t : ℝ) := t = I.a ∨ t = I.b
theorem tip_mem {I : Interval} {t : ℝ} (h : I.tip t) : t ∈ I.pts := by
  rcases h with rfl|rfl
  · exact Set.left_mem_Icc.mpr I.lt.le
  · exact Set.right_mem_Icc.mpr I.lt.le

def err (I : Interval) (K : ℝ) := max 0 K * ((I.b - I.a)^2 / 8)

theorem lower {I : Interval} {f : ℝ → ℝ} {K m t : ℝ} (ht : t ∈ I.pts)
    (h : Curved f I.a I.b K) (hm : ∀ a, I.tip a → m ≤ f a) : m - I.err K ≤ f t := by
  have q := lerp_ge (pos_mem I.lt ht) (hm _ (.inl rfl)) (hm _ (.inr rfl))
  exact le_trans (sub_le_sub q (mul_le_mul (le_max_right 0 K) (bump_le I.a I.b t)
    (bump_nonneg ht) (le_max_left ..))) (h t ht)
end Interval

namespace Branch
open Jet

def Pure (i j k : Branch) (X Y Z : Interval) (K : ℝ) :=
  ∀ r ∈ X.pts, ∀ u ∈ Y.pts, ∀ v ∈ Z.pts,
    i.At r ∧ r ≠ 0 ∧ (dot.v r)^2 < 1 ∧ (dot.v u)^2 < 1 ∧ (dot.v v)^2 < 1 ∧
    0 < Δ (dot.v r) (dot.v u) (dot.v v) ∧ (slice i j k u v).dd r ≤ K

variable {i j k : Branch} {X Y Z : Interval} {A B C m r u v : ℝ}

theorem Pure.line (h : Pure i j k X Y Z A) (hu : u ∈ Y.pts) (hv : v ∈ Z.pts) :
    Curved (fun r => value i j k r u v) X.a X.b A := by
  refine Jet.curved (f := slice i j k u v) X.lt (fun r hr =>
    (slice_val i j k (h r hr _ hu _ hv).2.1 u v).symm) ?_ ?_
  · intro r hr
    obtain ⟨hi,n,z,x,y,d,_⟩ := h r hr _ hu _ hv
    exact slice_at i j k hi n z x y d
  · exact fun r hr => (h r hr _ hu _ hv).2.2.2.2.2.2

theorem cell_lower (hx : r ∈ X.pts) (hy : u ∈ Y.pts) (hz : v ∈ Z.pts)
    (a : Pure i j k X Y Z A) (b : Pure j k i Y Z X B) (c : Pure k i j Z X Y C)
    (corners : ∀ x, X.tip x → ∀ y, Y.tip y → ∀ z, Z.tip z → m ≤ value i j k x y z) :
    m - X.err A - Y.err B - Z.err C ≤ value i j k r u v := by
  rw [← rotate i j k r u v, ← rotate j k i u v r]
  refine Interval.lower (f := fun z => value k i j z r u) (t:=v) hz (c.line hx hy) ?_
  intro z h
  rw [rotate j k i]
  refine Interval.lower (f := fun y => value j k i y z r) (t:=u) hy (b.line (Interval.tip_mem h) hx) ?_
  intro y t
  rw [rotate i j k]
  exact Interval.lower (f := fun x => value i j k x y z) (t:=r) hx (a.line (Interval.tip_mem t) (Interval.tip_mem h)) (fun x q => corners x q y t z h)
end Branch
end
end T31.Face

-- The local theorem audit includes private lemmas.
