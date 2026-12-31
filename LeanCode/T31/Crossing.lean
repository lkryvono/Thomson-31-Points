module
public import T31.Eligible

@[expose] public section
/-! Uniqueness of the edge carrying a positive nonedge charge. -/
namespace T31
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def Separated (Y : Config) : Prop := ∀ i j, i ≠ j → 0.519 < chord Y i j

theorem edge_range {Y : Config} (hy : admissible Y) (cap : Cap Y 0.845) (sep : Separated Y)
    (A : Faceted Y) {i j : Label} (e : A.Edge i j) : Unique.InRange ⟪Y i, Y j⟫ := by
  obtain ⟨ij,t,ht,hi,hj⟩ := (A.edge i j).mp e
  obtain ⟨n,s,hn,hs,on,_⟩ := A.tile_plane cap ht
  have low := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num : (0:ℝ) ≤ 0.845)
    (hs.trans_eq (on i hi).symm) (hs.trans_eq (on j hj).symm)
  have high := sep i j ij
  have dist := chord_sq hy.2 i j
  constructor
  · linarith
  · nlinarith

theorem eligible_convex {Y : Config} (hy : admissible Y) (cap : Cap Y 0.845) (sep : Separated Y)
    (A : Faceted Y) {i j k l : Label} (kl : k ≠ l)
    (t1 : {i,j,k} ∈ A.tiles) (t2 : {i,j,l} ∈ A.tiles)
    (ch : Eligible (chord Y i j ^ 2) (legs Y i j k l)) :
    0 < |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y i) (Y j) (Y k) +
      |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y i) (Y j) (Y l) ∧
    0 < |sideMap (Y i) (Y j) (Y l)| * Unique.ang (Y j) (Y i) (Y k) +
      |sideMap (Y i) (Y j) (Y k)| * Unique.ang (Y j) (Y i) (Y l) := by
  obtain ⟨ij,ik,jk⟩ := tile_ne A t1
  obtain ⟨-,il,jl⟩ := tile_ne A t2
  have h0 : (0:ℝ) ≤ 0.845 := by norm_num
  have sk := A.side_nonzero hy h0 cap t1 ij ik jk
  have sl := A.side_nonzero hy h0 cap t2 ij il jl
  have e (a b : Label) (ab : A.Edge a b) := edge_range hy cap sep A ab
  have a := A.tile_triangle ij ik jk t1
  have b := A.tile_triangle ij il jl t2
  have hh := hy.2
  simp only [legs,chord_sq hh] at ch
  constructor
  · apply Unique.eligible_scalar (e i j a.2.2.2.1) (e i k ((A.mask_sym ..).trans a.2.2.2.2.2))
      (e i l ((A.mask_sym ..).trans b.2.2.2.2.2)) sk sl
      (Unique.side_sq (hh i) (hh j) (hh k)) (Unique.side_sq (hh i) (hh j) (hh l))
    convert ch using 1
    ring
  · apply Unique.eligible_scalar (e j i ((A.mask_sym ..).trans a.2.2.2.1))
      (e j k a.2.2.2.2.1) (e j l b.2.2.2.2.1) sk sl
      (Unique.side_sq' (hh i) (hh j) (hh k)) (Unique.side_sq' (hh i) (hh j) (hh l))
    rw [real_inner_comm (Y j) (Y i)] at ch
    convert ch using 1
    ring

theorem eligible_unique {Y : Config} (hy : admissible Y) (cap : Cap Y 0.845) (sep : Separated Y)
    (A : Faceted Y) {i j i' j' k l : Label} (kl : k ≠ l)
    (t1 : {i,j,k} ∈ A.tiles) (t2 : {i,j,l} ∈ A.tiles)
    (t3 : {i',j',k} ∈ A.tiles) (t4 : {i',j',l} ∈ A.tiles)
    (ch : Eligible (chord Y i j ^ 2) (legs Y i j k l))
    (ch' : Eligible (chord Y i' j' ^ 2) (legs Y i' j' k l)) :
    ({i,j} : Finset Label) = {i',j'} := by
  obtain ⟨h1,h2⟩ := eligible_convex hy cap sep A kl t1 t2 ch
  obtain ⟨h3,h4⟩ := eligible_convex hy cap sep A kl t3 t4 ch'
  exact opposite_unique A hy cap kl t1 t2 t3 t4 h1 h2 h3 h4

end
end T31

-- The local theorem audit includes private lemmas.
