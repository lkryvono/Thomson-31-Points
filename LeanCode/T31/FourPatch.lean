module
public import T31.FourRim

@[expose] public section

/-! The precise combinatorial input to the four classes of patches.
The geometric and energetic exclusion for this pattern is an explicit
hypothesis. No global condition on quadrilaterals or pentagons is used. -/
namespace T31.CaseGeometry.Faceted
open Finset
noncomputable section
variable {Y : Config} {A : Faceted Y} {i j : Label}
namespace FourRing
variable (R : A.FourRing i j)

def inside (A : Faceted Y) (i j : Label) := A.star i ∪ A.star j
def core (A : Faceted Y) (i j : Label) := A.star i ∩ A.star j
def border (A : Faceted Y) (i j : Label) := inside A i j \ core A i j
def ordinary (A : Faceted Y) (i j : Label) (U : Finset Tri) := (A.tiles \ inside A i j) \ U

structure Patch (backFace : E → Tri) : Prop where
  center_i : (A.neighbors i).card = 4
  center_j : (A.neighbors j).card = 4
  at_edge : ∀ e ∈ R.rim, backFace e ∈ A.tiles ∧ e.1 ∈ backFace e ∧ e.2 ∈ backFace e ∧
    i ∉ backFace e ∧ j ∉ backFace e
  fronts : R.rim.image R.front = border A i j
  backs : R.rim.image backFace ⊆ A.tiles \ inside A i j
  n₀ : (core A i j).card = 2
  n₁ : (border A i j).card = 4
  n₂ : (ordinary A i j (R.rim.image backFace)).card = 48
  n₃ : (R.rim.image backFace).card = 4

theorem patch (hy : admissible Y) (cap : Cap Y 0.845) (fac : faces A.mask ⊆ A.tiles)
    (di : (A.neighbors i).card = 4) (dj : (A.neighbors j).card = 4) :
    ∃ backFace, R.Patch backFace := by
  have n₀ : (core A i j).card = 2 := A.star_inter hy (by norm_num) cap R.ij
  have n : (inside A i j).card = 6 := by
    have q := A.two_stars hy (by norm_num) cap R.ij
    unfold inside;omega
  have h : core A i j ⊆ inside A i j :=
    fun _ m => mem_union.mpr (.inl (mem_inter.mp m).1)
  have n₁ : (border A i j).card = 4 := by
    rw [border,card_sdiff_of_subset h,n,n₀]
  have front (e : E) (he : e ∈ R.rim) : R.front e ∈ A.tiles ∧ e.1 ∈ R.front e ∧ e.2 ∈ R.front e :=
    ⟨R.front_tile fac he,by simp [FourRing.front],by simp [FourRing.front]⟩
  have covered : R.rim.image R.front = border A i j := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      have u := R.on_front he
      simp only [border,inside,core,mem_sdiff,mem_union,mem_inter,mem_star,R.front_tile fac he,true_and]
      tauto
    · rw [card_image_of_injOn (R.injective R.front front),rim_card,n₁]
  choose! f hf a b c d using R.back hy cap fac
  have out : R.rim.image f ⊆ A.tiles \ inside A i j := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    simp [inside,mem_star,hf e he,c e he,d e he]
  have n₃ : (R.rim.image f).card = 4 := by
    rw [card_image_of_injOn (R.injective f (fun e he => ⟨hf e he,a e he,b e he⟩)),rim_card]
  refine ⟨f,di,dj,fun e he => ⟨hf e he,a e he,b e he,c e he,d e he⟩,covered,out,n₀,n₁,?_,n₃⟩
  have sub : inside A i j ⊆ A.tiles := union_subset (filter_subset _ _) (filter_subset _ _)
  have nt := (A.counts hy (by norm_num) cap fac).2.2.1
  rw [ordinary,card_sdiff_of_subset out,card_sdiff_of_subset sub,n,n₃,nt]
end FourRing

def Test2 (A : Faceted Y) : Prop :=
  ∀ i j (R : A.FourRing i j) f, R.Patch f → False

theorem independent_four (hy : admissible Y) (cap : Cap Y 0.845) (fac : faces A.mask ⊆ A.tiles)
    (test : A.Test2) (e : A.Edge i j) (di : (A.neighbors i).card = 4) :
    (A.neighbors j).card ≠ 4 := by
  intro dj
  obtain ⟨R⟩ := A.ring_of_four hy cap fac e di dj
  obtain ⟨f,h⟩ := R.patch hy cap fac di dj
  exact test i j R f h
end
end T31.CaseGeometry.Faceted

-- The local theorem audit includes private lemmas.
