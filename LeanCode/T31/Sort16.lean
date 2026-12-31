module
public import T31.P16Real

@[expose] public section

namespace T31.Face.P16
noncomputable section
open Search.P
abbrev Table := ℕ → ℕ → ℕ → ℤ
variable {p : Price} {W : Wt} {T : Tr} {i j k : ℕ} {fee : ℤ}

theorem valid.swap (h : valid p W T i j k fee) : valid p W T j i k fee := by
  intro u r v d
  exact (point_iff ..).mp ((point_iff ..).mpr (h r u v d.swap)).swap
theorem valid.rot (h : valid p W T i j k fee) : valid p W T j k i fee := by
  intro u v r d
  exact (point_iff ..).mp ((point_iff ..).mpr (h r u v d.rot.rot)).rot

def normalize (t : Table) (i j k : ℕ) :=
  if i ≤ j then
    if j ≤ k then t i j k else if i ≤ k then t i k j else t k i j
  else
    if i ≤ k then t j i k else if j ≤ k then t j k i else t k j i

theorem raw_sorted {t : Table}
    (ordered : ∀ i j k, i ≤ j → j ≤ k → k < 72 → valid p W T i j k (t i j k)) :
    RawOK (valid p W T) (normalize t) := by
  intro i j k hi hj hk
  unfold normalize
  split
  · split
    · exact ordered i j k (by omega) (by omega) hk
    · split
      · exact (ordered i k j (by omega) (by omega) hj).rot.swap.rot.rot
      · exact (ordered k i j (by omega) (by omega) hj).rot
  · split
    · exact (ordered j i k (by omega) (by omega) hk).swap
    · split
      · exact (ordered j k i (by omega) (by omega) hi).rot.rot
      · exact (ordered k j i (by omega) (by omega) hi).rot.swap

def Closed (p : Price) (W : Wt) (T : Tr) (t : Table) (x y z : Interval) :=
  ∀ i j k, i < 72 → j < 72 → k < 72 →
    ∀ r ∈ x.pts, ∀ u ∈ y.pts, ∀ v ∈ z.pts, Domain r u v →
      Point p W T (t i j k) i j k r u v

def On (p : Price) (W : Wt) (T : Tr) (t : Table) (i j k : ℕ) (X Y Z : Set ℝ) :=
  ∀ r ∈ X, ∀ u ∈ Y, ∀ v ∈ Z, Domain r u v → Point p W T (t i j k) i j k r u v

variable {t : Table} {X Y Z : Set ℝ}
theorem On.mono (h : On p W T t i j k X Y Z) {x y z : Set ℝ}
    (hx : x ⊆ X) (hy : y ⊆ Y) (hz : z ⊆ Z) : On p W T t i j k x y z :=
  fun r hr u hu v hv => h r (hx hr) u (hy hu) v (hz hv)
theorem On.join {x y : Set ℝ} (a : On p W T t i j k x Y Z)
    (b : On p W T t i j k y Y Z) (c : X ⊆ x ∪ y) : On p W T t i j k X Y Z := by
  intro r hr
  exact (c hr).elim (a r) (b r)
theorem On.split {x y z : Bool → Set ℝ}
    (pieces : ∀ a b c, On p W T t i j k (x a) (y b) (z c))
    (hx : X ⊆ x false ∪ x true) (hy : Y ⊆ y false ∪ y true) (hz : Z ⊆ z false ∪ z true) :
    On p W T t i j k X Y Z := by
  intro r hr u hu v hv dom
  have pick : ∀ (f : Bool → Set ℝ) (s : ℝ), s ∈ f false ∪ f true → ∃ k, s ∈ f k :=
    fun f s h => h.elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
  obtain ⟨a,ha⟩ := pick x r (hx hr)
  obtain ⟨b,hb⟩ := pick y u (hy hu)
  obtain ⟨c,hc⟩ := pick z v (hz hv)
  exact pieces a b c r ha u hb v hc dom

theorem On.rejected (bad : ∀ r ∈ X, ∀ u ∈ Y, ∀ v ∈ Z, ¬Domain r u v) :
    On p W T t i j k X Y Z :=
  fun r hr u hu v hv d => (bad r hr u hu v hv d).elim

theorem raw_cover {α : Type} (P : α → Set ℝ)
    (cover : ∀ r ∈ Set.Icc (0.519:ℝ) 1.0623, ∃ a, r ∈ P a)
    (all : ∀ i j k, i ≤ j → j ≤ k → k < 72 →
      ∀ a b c, On p W T t i j k (P a) (P b) (P c)) :
    RawOK (valid p W T) (normalize t) := by
  apply raw_sorted
  intro i j k ij jk hk r u v h
  obtain ⟨a,ha⟩ := cover r h.1
  obtain ⟨b,hb⟩ := cover u h.2.1
  obtain ⟨c,hc⟩ := cover v h.2.2.1
  exact (point_iff ..).mp (all i j k ij jk hk a b c r ha u hb v hc h)
end
end T31.Face.P16
