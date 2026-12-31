module
public import T31.R6.Assembly

@[expose] public section

/-! Sum a cost attached to each directed edge in two ways. The chosen orientation
of the triangle at i has j followed by k, so its ordered spokes are ij,jk,ki. -/
namespace T31.Rims
open CaseGeometry Face Finset
noncomputable section
set_option maxHeartbeats 800000
variable {Y : Config} {A : Faceted Y} {i j k : Label}
abbrev Fee := Label → Label → ℝ

def arrow (A : Faceted Y) (f : Fee) : Corners.Cost :=
  fun i j k => (if A.atlas.turn j i = k then f i j else 0) +
               (if A.atlas.turn k i = j then f i k else 0)

def charge (A : Faceted Y) (f : Fee) := Corners.bill (arrow A f) A
def total (A : Faceted Y) (f : Fee) := ∑ i, ∑ j ∈ A.neighbors i, f i j

theorem at_arrow (g : Ready31 A) (f : Fee) (t : A.atlas.Tri j i k) :
    arrow A f i j k = f i j := by
  have r : A.atlas.turn k i ≠ j := fun h =>
    t.a.not_rev g.sphere.toRegular ⟨g.sphere.rev t.b.edge,h⟩
  simp [arrow,t.a.next,r]

theorem at_charge (g : Ready31 A) (f : Fee) (t : A.atlas.Tri j i k)
    (ht : {i,j,k} ∈ A.tiles) :
    charge A f {i,j,k} = f i j + f j k + f k i := by
  have h : Corners.Symm (arrow A f) := fun _ _ _ => add_comm _ _
  rw [charge,Corners.at_tile _ _ h ht,at_arrow g f t,at_arrow g f t.rot.rot,at_arrow g f t.rot]

theorem tri_rev (A : Faceted Y) (i j k : Label) :
    triangle A.mask i j k ↔ triangle A.mask i k j := by
  have h (x y : Label) (t : triangle A.mask i x y) : triangle A.mask i y x :=
    ⟨t.2.2.1.symm,t.2.1.symm,t.1.symm,(A.mask_sym ..).trans t.2.2.2.2.2,
      (A.mask_sym ..).trans t.2.2.2.2.1,(A.mask_sym ..).trans t.2.2.2.1⟩
  exact ⟨h _ _,h _ _⟩

theorem step (g : Ready31 A) (e : A.Edge i j) : A.atlas.Tri j i (A.atlas.turn j i) := by
  obtain ⟨k,t⟩ := A.pure_atlas g.geo.admiss (by norm_num) g.geo.cap g.geo.facial j i (g.sphere.rev e)
  rw [t.a.next]
  exact t

theorem triangle_step (g : Ready31 A) (e : A.Edge i j) : triangle A.mask i j (A.atlas.turn j i) := by
  have t := step g e
  exact ⟨g.sphere.ne e,g.sphere.ne (g.sphere.rev t.c.edge),g.sphere.ne (g.sphere.rev t.b.edge),
    e,g.sphere.rev t.c.edge,g.sphere.rev t.b.edge⟩

theorem charge_sum (g : Ready31 A) (f : Fee) :
    ∑ s ∈ A.tiles, charge A f s = total A f := by
  rw [charge,Corners.by_center _ _ g.geo,total]
  apply sum_congr rfl
  intro i _
  unfold arrow
  have split (p : Prop) [Decidable p] (x y : ℝ) : (if p then x+y else 0) =
      (if p then x else 0) + (if p then y else 0) := by split <;> simp
  simp_rw [split,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib,Faceted.neighbors,sum_filter]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib]
  have h (k : Label) :
      (if j < k ∧ triangle A.mask i j k then (if A.atlas.turn j i = k then f i j else 0) else 0) +
      (if k < j ∧ triangle A.mask i k j then (if A.atlas.turn j i = k then f i j else 0) else 0) =
      if A.atlas.turn j i = k then (if adjacent A.mask i j = true then f i j else 0) else 0 := by
    by_cases q : A.atlas.turn j i = k
    · by_cases e : adjacent A.mask i j = true
      · have a := triangle_step g (i:=i) (j:=j) e
        rw [q] at a
        rcases a.2.1.lt_or_gt with lt|lt
        · simp [lt,lt.not_gt,a,e,q]
        · simp [lt,lt.not_gt,(tri_rev A ..).mp a,e,q]
      · have a : ¬ triangle A.mask i j k := fun t => e t.2.2.2.1
        simp [e,a,← tri_rev A i j k]
    · simp [q]
  simp_rw [h]
  simp

theorem cancel (g : Ready31 A) (f : Fee) (rev : ∀ i j, A.Edge i j → f i j = -f j i) :
    total A f = 0 := by
  have z : total A f = -total A f := by
    unfold total Faceted.neighbors
    simp_rw [sum_filter]
    conv_lhs => rw [sum_comm]
    simp_rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases a : adjacent A.mask i j = true
    · rw [if_pos a,if_pos (show adjacent A.mask j i = true from g.sphere.rev a),rev i j a,neg_neg]
    · have h : adjacent A.mask j i ≠ true := fun t => a (g.sphere.rev t)
      simp [a,h]
  linarith

end
end T31.Rims
