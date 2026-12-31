module
public import T31.HullEulerPhysical
public import T31.HullPhysicalAngles
public import T31.HullLowerDegree
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! P4. Exposed pairs and actual triangle incidence precede the P5 faciality
input. The global count uses faciality, via the regular atlas of T28. -/
namespace T31
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def Cap (Y : Config) (h : ℝ) : Prop := ∀ n : V, ‖n‖ = 1 → ∃ i, h < ⟪n, Y i⟫

namespace CaseGeometry.Faceted
variable {Y : Config} (A : Faceted Y)
def Edge (i j : Label) : Prop := adjacent A.mask i j = true

/-- Count actual incident triangles, without assuming that every 3-clique is a tile. -/
theorem two_tiles (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h)
    (i j : Label) (edge : A.Edge i j) :
    (univ.filter fun k => ({i,j,k} : Finset Label) ∈ A.tiles).card = 2 := by
  obtain ⟨ij,s,hs,hi,hj⟩ := (A.edge i j).mp edge
  obtain ⟨k,ik,jk,rfl⟩ := third_of_tile (A.tile_card hs) ij hi hj
  obtain ⟨l,il,jl,kl,hother,across⟩ := A.other_side hy hh cap hs ij ik jk
  have eq : (univ.filter fun z => ({i,j,z} : Finset Label) ∈ A.tiles) = {k,l} := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hz
      have c := A.tile_card hz
      have iz : i ≠ z := by rintro rfl; simp [ij,ij.symm] at c
      have jz : j ≠ z := by rintro rfl; simp [ij] at c
      by_contra! diff
      have zk := A.opposite_sides hy hh cap hs hz ij ik jk iz jz diff.1.symm
      have zl := A.opposite_sides hy hh cap hother hz ij il jl iz jz diff.2.symm
      rcases mul_neg_iff.mp across with ac|ac <;> rcases mul_neg_iff.mp zk with v|v <;>
        rcases mul_neg_iff.mp zl with w|w <;> obtain ⟨a,b⟩ := ac <;> obtain ⟨c,d⟩ := v <;>
        obtain ⟨e,f⟩ := w <;> linarith
    · rintro (rfl|rfl)
      · exact hs
      · exact hother
  rw [eq]
  simp [kl]

/-- Every tile occurs as an oriented dart face and conversely. -/
theorem surface_eq_tiles (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h)
    (facial : faces A.mask ⊆ A.tiles) : A.atlas.surface = A.tiles := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨d,_,rfl⟩ := mem_image.mp hs
    exact facial (triangle_in_faces A.mask_sym (A.as_positive hy hh cap facial d).1)
  · intro hs
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (A.tile_card hs)
    rcases A.face_or_reverse hy hh cap facial (A.tile_triangle ij ik jk hs) with f|g
    · refine mem_image.mpr ⟨⟨(i,j),f.1.2.2.2.1⟩,mem_univ _,?_⟩
      change ({i,j,A.nextLabel i j}:Finset Label)=_
      rw [A.unique_next (A.positive_exists hy hh cap facial f.1.2.2.2.1) f]
    · refine mem_image.mpr ⟨⟨(k,j),g.1.2.2.2.1⟩,mem_univ _,?_⟩
      change ({k,j,A.nextLabel k j}:Finset Label)=_
      rw [A.unique_next (A.positive_exists hy hh cap facial g.1.2.2.2.1) g]
      ext t;simp only [mem_insert,mem_singleton];tauto

def pairs : Finset (Label × Label) := univ.filter fun p => p.1 < p.2
def edges := pairs.filter fun p => adjacent A.mask p.1 p.2 = true

set_option maxRecDepth 20000 in
theorem pairs_card : pairs.card = 465 := by decide +kernel

theorem counts (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h)
    (facial : faces A.mask ⊆ A.tiles) :
    A.atlas.Sphere ∧ A.edges.card = 87 ∧ A.tiles.card = 58 ∧
    (pairs \ A.edges).card = 378 ∧ (∑ i, (A.neighbors i).card) = 174 := by
  classical
  obtain ⟨sphere,total⟩ := A.sphere_counts hy hh cap facial (A.lower_degree hy hh cap facial)
  have he := sphere.toRegular.edge_count
  have hf := sphere.toRegular.face_count (A.pure_atlas hy hh cap facial)
  rw [Fintype.card_coe,A.surface_eq_tiles hy hh cap facial] at hf
  have hd := Hull27.Atlas.Regular.total_nbr A.atlas
  have heq : Fintype.card (Hull27.Seg A.atlas) = A.edges.card := by
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext p
    simp only [edges,pairs,mem_filter,mem_univ,true_and]
    exact and_comm
  rw [heq] at he
  simp only [← A.nbr_eq]
  exact ⟨sphere, by omega, by omega, by
    rw [card_sdiff_of_subset (show A.edges ⊆ pairs from filter_subset _ _),pairs_card]
    omega, total⟩

end CaseGeometry.Faceted
namespace Two
theorem edge_of_exposed {Y : Config} (hy : admissible Y) (A : Faceted Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h)
    {i j : Label} (ij : i ≠ j) {m : V} {d : ℝ} (mi : ⟪m, Y i⟫ = d) (mj : ⟪m, Y j⟫ = d)
    (lt : ∀ z, z ≠ i → z ≠ j → ⟪m, Y z⟫ < d) : A.Edge i j := by
  classical
  have le : ∀ z, ⟪m, Y z⟫ ≤ d := fun z => by
    by_cases zi : z = i
    · rw [zi, mi]
    by_cases zj : z = j
    · rw [zj, mj]
    exact (lt z zi zj).le
  have hull : convexHull ℝ (Set.range Y) ⊆ {p | ⟪m, p⟫ ≤ d} :=
    convexHull_min (by rintro _ ⟨z, rfl⟩; exact le z) (convex_halfSpace_le ((innerSL ℝ m).isLinear) d)
  have pin : edgeMid (Y i) (Y j) ∈ convexHull ℝ (Set.range Y) :=
    convexHull_mono (Set.image_subset_range _ _) (midpoint_mem Y i j)
  have pd : ⟪m, edgeMid (Y i) (Y j)⟫ = d := by
    rw [edgeMid, inner_add_right, inner_smul_right, inner_smul_right, mi, mj]; ring
  have m0 : 0 < ⟪m, m⟫ := by
    rw [real_inner_self_eq_norm_sq]
    refine pow_pos (norm_pos_iff.mpr ?_) 2
    rintro rfl
    obtain ⟨z, hz⟩ : ∃ z, z ∉ ({i, j} : Finset Label) := by
      by_contra no
      push Not at no
      have := card_le_card (fun z _ => no z : (univ : Finset Label) ⊆ {i, j})
      rw [card_univ, Fintype.card_fin] at this
      have := card_le_two (a := i) (b := j)
      omega
    simp only [mem_insert, mem_singleton, not_or] at hz
    have := lt z hz.1 hz.2
    simp only [inner_zero_left] at this mi
    linarith
  have fr : edgeMid (Y i) (Y j) ∈ frontier (convexHull ℝ (Set.range Y)) := by
    refine (mem_frontier_iff_notMem_interior pin).mpr fun inn => ?_
    have c : Filter.Tendsto (fun e : ℝ => edgeMid (Y i) (Y j) + e • m) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (edgeMid (Y i) (Y j))) := by
      have : Continuous fun e : ℝ => edgeMid (Y i) (Y j) + e • m := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have ev := c.eventually (mem_interior_iff_mem_nhds.mp inn)
    obtain ⟨e, he, e0⟩ := (ev.and self_mem_nhdsWithin).exists
    have := hull he
    simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, pd] at this
    have := mul_pos (Set.mem_Ioi.mp e0) m0
    linarith
  rw [A.boundary_tiles hy hh cap] at fr
  simp only [Set.mem_iUnion, exists_prop] at fr
  obtain ⟨t, ht, pt⟩ := fr
  have both : edgeMid (Y i) (Y j) ∈ geomCell Y (onPlane Y t m d) := by
    rw [cutFace Y t m d fun z _ => le z]; exact ⟨pt, pd⟩
  have sub : ∀ z ∈ onPlane Y t m d, z ∈ t ∧ (z = i ∨ z = j) := by
    intro z hz
    obtain ⟨zt, zd⟩ := mem_filter.mp hz
    refine ⟨zt, ?_⟩
    by_contra no
    push Not at no
    exact (lt z no.1 no.2).ne zd
  have dis : Y i ≠ Y j := fun e => ij (hy.1 e)
  have single : ∀ a b : Label, a ≠ b → Y a ≠ Y b → (∀ z ∈ onPlane Y t m d, z = b) → edgeMid (Y a) (Y b) ∉ geomCell Y (onPlane Y t m d) := by
    intro a b _ nab one mem
    have : geomCell Y (onPlane Y t m d) ⊆ {Y b} := by
      refine convexHull_min ?_ (convex_singleton _)
      rintro _ ⟨z, hz, rfl⟩
      rw [one z hz]; rfl
    have e := this mem
    rw [Set.mem_singleton_iff, edgeMid] at e
    apply nab
    have : (1/2 : ℝ) • Y a = (1/2 : ℝ) • Y b := by
      have h2 : Y b = (1/2 : ℝ) • Y b + (1/2 : ℝ) • Y b := by rw [← add_smul]; norm_num
      exact add_right_cancel (e.trans h2)
    exact smul_right_injective V (by norm_num : (1/2 : ℝ) ≠ 0) this
  have hi : i ∈ t := by
    by_contra no
    refine single i j ij dis (fun z hz => ?_) both
    obtain ⟨zt, rfl | e⟩ := sub z hz
    · exact absurd zt no
    · exact e
  have hj : j ∈ t := by
    by_contra no
    have both' : edgeMid (Y j) (Y i) ∈ geomCell Y (onPlane Y t m d) := by
      rw [edgeMid, add_comm]; exact both
    refine single j i ij.symm dis.symm (fun z hz => ?_) both'
    obtain ⟨zt, e | rfl⟩ := sub z hz
    · exact e
    · exact absurd zt no
  exact (A.edge i j).mpr ⟨ij, t, ht, hi, hj⟩

end Two
end
end T31

-- The local theorem audit includes private lemmas.
