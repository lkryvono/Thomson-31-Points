module
public import T31.LabelCore
public import T31.Corners
public import T31.P16Real

@[expose] public section

/-! Binding to the actual facets. The list projected from a code is a
bijection of the tiles, and every directed side occurs as often as its
reverse. The latter is the only orientation information used. -/
noncomputable section
namespace T31.Labels
open Finset Face CaseGeometry CaseGeometry.Faceted
open scoped RealInnerProductSpace
variable {Y : Config} {A : Faceted Y}
abbrev Numbering := Equiv.Perm Label
def vertex (σ : Numbering) (n : ℕ) := σ (Fin.ofNat 31 n)
def tile (σ : Numbering) (t : Trio) : Finset Label := {vertex σ t.i,vertex σ t.j,vertex σ t.k}
def arrows (t : Trio) := [(t.j,t.k),(t.k,t.i),(t.i,t.j)]
def darts (s : ℕ) := (faces s).flatMap arrows
structure Realizes (A : Faceted Y) (σ : Numbering) (s : ℕ) : Prop where
  indices : ∀ t ∈ faces s, t.i < 31 ∧ t.j < 31 ∧ t.k < 31
  tiles : ((faces s).map (tile σ)).Perm A.tiles.toList
  balanced : ((darts s).map Prod.swap).Perm (darts s)

theorem Realizes.tile_mem {σ s} (r : Realizes A σ s) {t : Trio} (ht : t ∈ faces s) :
    tile σ t ∈ A.tiles := mem_toList.mp (r.tiles.mem_iff.mp (List.mem_map_of_mem ht))

theorem dot_chord (hy : admissible Y) (i j : Label) :
    Jet.dot.v (chord Y i j) = ⟪Y i, Y j⟫ := (inner_eq_chord hy.2 i j).symm
theorem rev (Y : Config) (i j : Label) : chord Y i j = chord Y j i := norm_sub_rev _ _
theorem tile_domain (g : Geometry A) (b : Bounds31 Y) {i j k : Label} (t : {i,j,k} ∈ A.tiles) :
    P16.Domain (chord Y j k) (chord Y k i) (chord Y i j) := by
  have ran {u v : Label} (e : A.Edge u v) : chord Y u v ∈ Set.Icc (0.519:ℝ) 1.0623 :=
    ⟨(g.sep _ _ e.ne).le,(g.short _ _ e).le⟩
  refine ⟨ran (on_edge'' t),ran (on_edge' t).rev,ran (on_edge t),?_,?_⟩
  · rcases side16_on_tiles A b t with h|h|h
    · exact .inr (.inr h.le)
    · exact .inl h.le
    · exact .inr (.inl h.le)
  · rw [rev Y k i,dot_chord g.admiss,dot_chord g.admiss,dot_chord g.admiss]
    obtain ⟨n,d,hn,lo,on,_⟩ := A.tile_plane g.cap t
    exact PhysicalFace.support_from_plane _ _ _ _ hn (g.admiss.2 i) (g.admiss.2 j)
      (g.admiss.2 k) (g.admiss.1.ne (tile_ne A t).1) (on i (by simp)) (on j (by simp))
      (on k (by simp)) (by norm_num) lo.le (by norm_num)

theorem swapF (p : Price) (x y z : ℝ) : p.F x z y = p.F x y z := by
  rw [Price.F,Price.F,p.part_symm x z y,p.part_symm z y x,p.part_symm y x z]
  ring
theorem rotF (p : Price) (x y z : ℝ) : p.F y z x = p.F x y z := by
  unfold Price.F; ring

theorem physical_F (p : Price) {i j k : Label} (ht : {i,j,k} ∈ A.tiles) :
    p.tileValue A {i,j,k} = p.F (chord Y j k) (chord Y k i) (chord Y i j) := by
  have sorted (x y z : Label) (xy : x < y) (yz : y < z)
      (e : ({x,y,z} : Finset Label) = {i,j,k}) :
      p.tileValue A {i,j,k} = p.F (chord Y x y) (chord Y x z) (chord Y y z) := by
    have t : {x,y,z} ∈ A.tiles := by rwa [e]
    rw [← e,p.tile_sorted A xy yz t]
  obtain ⟨ij,ik,jk⟩ := tile_ne A ht
  rcases ij.lt_or_gt with ij | ji
  · rcases jk.lt_or_gt with jk | kj
    · rw [sorted _ _ _ ij jk rfl,rev Y k i] <;> simp only [Price.F,p.part_symm] <;> ring
    · rcases ik.lt_or_gt with ik | ki
      · rw [sorted _ _ _ ik kj (by ext; simp;tauto),rev Y k i,rev Y k j] <;> simp only [Price.F,p.part_symm] <;> ring
      · rw [sorted _ _ _ ki ij (by ext; simp;tauto),rev Y k j] <;> simp only [Price.F,p.part_symm] <;> ring
  · rcases ik.lt_or_gt with ik | ki
    · rw [sorted _ _ _ ji ik (by ext; simp;tauto),rev Y j i,rev Y k i] <;> simp only [Price.F,p.part_symm] <;> ring
    · rcases jk.lt_or_gt with jk | kj
      · rw [sorted _ _ _ jk ki (by ext; simp;tauto),rev Y j i] <;> simp only [Price.F,p.part_symm] <;> ring
      · rw [sorted _ _ _ kj ji (by ext; simp;tauto),rev Y j i,rev Y k j]
end T31.Labels

-- The local theorem audit includes private lemmas.
