module
public import T31.Facial

@[expose] public section

/-! P6 for W31. A chord between the two remaining tips would close a
six-vertex octahedron. The argument only uses two common neighbors,
one link cycle per vertex, and connectedness. -/
namespace T31.CaseGeometry.Faceted
open Finset
noncomputable section
variable {Y : Config} {A : Faceted Y} {i j k l : Label}

theorem Edge.rev (h : A.Edge i j) : A.Edge j i := (A.mask_sym ..).trans h
theorem Edge.ne (h : A.Edge i j) : i ≠ j := ((A.edge ..).mp h).1
theorem Edge.tile (h : A.Edge i j) (fac : faces A.mask ⊆ A.tiles)
    (a : A.Edge i k) (b : A.Edge j k) : {i,j,k} ∈ A.tiles :=
  fac (triangle_in_faces A.mask_sym ⟨h.ne,b.ne,a.ne.symm,h,b,a.rev⟩)

theorem Edge.member (h : A.Edge i j) : j ∈ A.neighbors i := (A.neighbor_iff ..).mpr h

theorem on_edge (t : {i,j,k} ∈ A.tiles) : A.Edge i j :=
  (A.edge ..).mpr ⟨(tile_ne A t).1,_,t,by simp,by simp⟩

theorem on_edge' (t : {i,j,k} ∈ A.tiles) : A.Edge i k :=
  (A.edge ..).mpr ⟨(tile_ne A t).2.1,_,t,by simp,by simp⟩

theorem on_edge'' (t : {i,j,k} ∈ A.tiles) : A.Edge j k :=
  (A.edge ..).mpr ⟨(tile_ne A t).2.2,_,t,by simp,by simp⟩

variable (A)

theorem no_dense_six (hy : admissible Y) (cap : Cap Y 0.845) (fac : faces A.mask ⊆ A.tiles)
    (S : Finset Label) (six : S.card = 6)
    (dense : ∀ i ∈ S, 4 ≤ (S ∩ A.neighbors i).card) : False := by
  have full (x y) (hx : x ∈ S) (hyy : y ∈ S) (e : A.Edge x y) : A.common x y ⊆ S := by
    let U := S ∩ A.neighbors x
    let W := S ∩ A.neighbors y
    have hu : 4 ≤ U.card := dense _ hx
    have hw : 4 ≤ W.card := dense _ hyy
    have le : U ∪ W ⊆ S := union_subset inter_subset_left inter_subset_left
    have bd := (card_le_card le).trans six.le
    have n := card_union_add_card_inter U W
    have l : 2 ≤ (U ∩ W).card := by omega
    have sub : U ∩ W ⊆ A.common x y := by
      intro z hz
      obtain ⟨p,q⟩ := mem_inter.mp hz
      have a : A.Edge x z := (A.neighbor_iff ..).mp (mem_inter.mp p).2
      have b : A.Edge y z := (A.neighbor_iff ..).mp (mem_inter.mp q).2
      exact (A.incident_labels ..).mpr ⟨e.ne,b.ne,a.ne.symm,e,b,a.rev⟩
    have c := A.two_incident hy (by norm_num) cap fac x y e
    rw [← eq_of_subset_of_card_le sub (c.le.trans l)]
    exact fun _ h => (mem_inter.mp (mem_inter.mp h).1).1
  have closed : Hull27.ClosedOn (adjacent A.mask) (Hull27.support (adjacent A.mask)) (· ∈ S) := by
    intro x y _ _ xy hx
    obtain ⟨u,hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (dense _ hx))
    obtain ⟨a,b⟩ := mem_inter.mp hu
    exact link_closed A hy cap fac x (· ∈ S)
      (fun z w t hz => full _ _ hx hz t.2.2.2.1 ((A.incident_labels ..).mpr t))
      ((A.neighbor_iff ..).mp b) a y xy
  have present (x) : x ∈ Hull27.support (adjacent A.mask) := by
    obtain ⟨y,hy⟩ := A.neighbors_nonempty hy (by norm_num) cap x
    exact Hull27.mem_support.mpr ⟨y,(A.neighbor_iff ..).mp hy⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have eq : S = univ := eq_univ_of_forall fun y =>
    A.connected_graph hy (by norm_num) cap _ closed x (present _) hx y (present _)
  rw [eq,card_univ,Fintype.card_fin] at six
  contradiction

theorem four_link (hy : admissible Y) (cap : Cap Y 0.845) (fac : faces A.mask ⊆ A.tiles)
    (di : (A.neighbors i).card = 4) (e : A.Edge i j)
    (a : A.Edge i k) (b : A.Edge j k) (c : A.Edge i l) (d : A.Edge j l)
    (kl : k ≠ l) (non : ¬ A.Edge k l) :
    ∃ u, A.Edge i u ∧ ¬ A.Edge j u ∧ A.Edge k u ∧ A.Edge l u ∧ j ≠ u := by
  obtain ⟨u,iu,ku,ju,t,_⟩ := A.other_side hy (by norm_num) cap (a.tile fac e b.rev) a.ne e.ne b.ne.symm
  have e1 := on_edge' t
  have e2 := on_edge'' t
  have lu : l ≠ u := by rintro rfl;exact non e2
  have no := opposite_nonedge hy cap A fac ju (a.tile fac e b.rev) t
  let S : Finset Label := {j,k,l,u}
  have eq : S = A.neighbors i := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact e.member
      · exact a.member
      · exact c.member
      · exact e1.member
    · simp [di,S,b.ne,d.ne,kl,lu,ku,ju]
  obtain ⟨v,_,_,jv,s,_⟩ := A.other_side hy (by norm_num) cap (c.tile fac e d.rev) c.ne e.ne d.ne.symm
  have m := (on_edge' s).member
  rw [←eq] at m
  have lv := on_edge'' s
  simp only [S,mem_insert,mem_singleton] at m
  have vu : v = u := by
    rcases m with h|h|h|h
    · exact (jv h.symm).elim
    · exact (non (h ▸ lv.rev)).elim
    · exact (lv.ne h.symm).elim
    · exact h
  exact ⟨u,e1,no,e2,vu ▸ lv,ju⟩
end
end T31.CaseGeometry.Faceted

-- The local theorem audit includes private lemmas.
