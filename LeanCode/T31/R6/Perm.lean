module
public import T31.R6.Pair31

@[expose] public section

namespace T31.Assembly
open CaseGeometry Finset
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open scoped RealInnerProductSpace
variable {Y : Config} (ρ : Equiv.Perm Label) (A : Faceted Y)
namespace Change

theorem member {s : Finset Label} {i : Label} : ρ i ∈ s.image ρ ↔ i ∈ s := by
  simp [mem_image]
theorem inject : Function.Injective (fun s : Finset Label => s.image ρ) := by
  intro s t e
  ext i
  rw [← member ρ (i:=i),← member ρ (s:=t) (i:=i),show s.image ρ = t.image ρ from e]

theorem facet {S : Finset Label} (h : S ∈ facetSets (Y ∘ ρ)) : S.image ρ ∈ facetSets Y := by
  obtain ⟨n,Q,hQ⟩ := (mem_facets _ _).mp h
  obtain ⟨i,hi⟩ := Q.attained
  let R : SupportingPlane Y := ⟨Q.n,Q.d,Q.unit,fun j => by simpa using Q.upper (ρ.symm j),ρ i,hi⟩
  apply (mem_facets _ _).mpr
  refine ⟨by rwa [card_image_of_injective _ ρ.injective],R,?_⟩
  ext j
  obtain ⟨k,rfl⟩ := ρ.surjective j
  rw [member,← hQ,Q.mem_labels,R.mem_labels]
  rfl

variable {ρ} {S : Finset Label}
theorem atSide {i j : Label} (hi : i ∈ S.erase (ρ.symm j)) : ρ i ∈ (S.image ρ).erase j := by
  rw [mem_erase,member,Ne,← ρ.eq_symm_apply]
  exact mem_erase.mp hi

def chart (F : FanCoordinates Y (S.image ρ)) : FanCoordinates (Y ∘ ρ) S where
  anchor := ρ.symm F.anchor
  member := (member ρ).mp (by rw [Equiv.apply_symm_apply];exact F.member)
  slope := F.slope ∘ ρ
  a := F.a
  b := F.b
  c := F.c
  map := F.map
  origin := by simp [F.origin]
  injective := F.injective
  positive := fun _ h => F.positive _ (atSide h)
  curvature := F.curvature
  separate := fun _ hi _ hj e => ρ.injective (F.separate (atSide hi) (atSide hj) e)
  point := fun _ h => F.point _ (atSide h)

theorem slopes (F : FanCoordinates Y (S.image ρ)) : (chart F).slopes = F.slopes := by
  classical
  ext x
  simp only [FanCoordinates.slopes,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨ρ i,atSide hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨k,rfl⟩ := ρ.surjective i
    rw [mem_erase,member,Ne,← ρ.eq_symm_apply] at hi
    exact ⟨k,mem_erase.mpr hi,rfl⟩

theorem tile (F : FanCoordinates Y (S.image ρ)) {t : Finset Label}
    (ht : t ∈ (chart F).tiles) : t.image ρ ∈ F.tiles := by
  classical
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hp).1
  have hc := (mem_filter.mp hp).2
  rw [slopes] at hc
  refine mem_image.mpr ⟨(ρ i,ρ j),mem_filter.mpr ⟨mem_product.mpr ⟨atSide hi,atSide hj⟩,hc⟩,?_⟩
  simp [chart]
end Change

structure Mapped (B : Faceted (Y ∘ ρ)) : Prop where
  ready : Ready31 B
  tiles : ∀ s, s ∈ B.tiles ↔ s.image ρ ∈ A.tiles
  edges : ∀ i j, B.Edge i j ↔ A.Edge (ρ i) (ρ j)

theorem renumber (hy : minimizes Y) (g : Ready31 A) : ∃ B, Mapped ρ A B := by
  have t : T31.Congruent (Y ∘ ρ) Y := ⟨LinearIsometryEquiv.refl ℝ _,ρ,fun _ => rfl⟩
  have m : minimizes (Y ∘ ρ) := ⟨admissible_congruent t hy.1,
    fun Z h => (energy_congruent t).trans_le (hy.2 Z h)⟩
  have b := p3 _ m (stationary_of_minimizes m) (Orbit.minimum_ceiling m)
  let U := chooseFacets m.1 (by norm_num) b.cap
  let B : Faceted (Y ∘ ρ) := ⟨U.normal,U.labels,fun S h =>
    Change.chart (A.coordinates (S.image ρ) (Change.facet ρ h))⟩
  have nt := noThree31 m b B
  have gb := ready B m.1 b nt (test2_31 m B (geometry_of_bounds B m.1 b nt))
  have eq : B.tiles.image (fun s => s.image ρ) = A.tiles := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ (Change.inject ρ),g.tiles,gb.tiles])
    intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    obtain ⟨S,hS,h⟩ := (B.mem_tiles u).mp hu
    exact (A.mem_tiles _).mpr ⟨_,Change.facet ρ hS,Change.tile _ h⟩
  refine ⟨B,gb,?_,?_⟩
  · intro s
    rw [← eq,mem_image]
    exact ⟨fun h => ⟨s,h,rfl⟩,fun ⟨t,h,a⟩ => Change.inject ρ a ▸ h⟩
  intro i j
  rw [Faceted.Edge,Faceted.Edge,A.edge,B.edge,← eq]
  constructor
  · rintro ⟨d,x,h,u,v⟩
    exact ⟨ρ.injective.ne d,x.image ρ,mem_image_of_mem _ h,(Change.member ρ).mpr u,(Change.member ρ).mpr v⟩
  · rintro ⟨d,x,h,u,v⟩
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact ⟨fun h => d (congrArg ρ h),s,hs,(Change.member ρ).mp u,(Change.member ρ).mp v⟩
end
end T31.Assembly
