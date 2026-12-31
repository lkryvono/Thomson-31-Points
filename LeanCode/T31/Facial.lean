module
public import T31.DiskCount

@[expose] public section

/-! P5. The remaining analytic input is the exclusion of trivalence.
All incidence statements below use actual tiles before faciality. -/
namespace T31.CaseGeometry.Faceted
open Finset
noncomputable section
variable {Y : Config} (A : Faceted Y)

def NoThree : Prop := ∀ i, (A.neighbors i).card ≠ 3

theorem degree_four (hy : admissible Y) (cap : Cap Y 0.845) (nt : A.NoThree)
    (i : Label) : 4 ≤ (A.neighbors i).card := by
  have := A.degree_three hy (by norm_num) cap i
  have := nt i
  omega

theorem empty_cycle (hy : admissible Y) (cap : Cap Y 0.845) (sep : Separated Y)
    (nt : A.NoThree) {i j k : Label} (cy : triangle A.mask i j k) : EmptyCycle Y i j k := by
  intro v iv jv kv r s t hr hs ht eq
  have inside : Disk.Inside Y i j k v :=
    ⟨by simp [iv.symm,jv.symm,kv.symm],r,s,t,hr,hs,ht,eq⟩
  have outside : ¬ A.neighbors v ⊆ ({i,j,k}:Finset Label) := by
    intro sub
    have := (A.degree_four hy cap nt v).trans (card_le_card sub)
    rw [card_eq_three.mpr ⟨i,j,k,cy.1,cy.2.2.1.symm,cy.2.1,rfl⟩] at this
    contradiction
  obtain ⟨w,hw,q⟩ := not_subset.mp outside
  have e := (A.neighbor_iff ..).mp hw
  have iw := Disk.stays A hy cap cy inside e q
  have sub := union_subset (Disk.star_sub A inside) (Disk.star_sub A iw)
  have f := (card_le_card sub).trans (Disk.count A hy cap sep cy)
  have m := A.two_stars hy (by norm_num) cap e
  have a := A.degree_four hy cap nt v
  have b := A.degree_four hy cap nt w
  omega

theorem facial (hy : admissible Y) (cap : Cap Y 0.845) (sep : Separated Y) (nt : A.NoThree) :
    faces A.mask ⊆ A.tiles := by
  intro t ht
  obtain ⟨ht,h⟩ := mem_filter.mp ht
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp ht).2
  have cy : triangle A.mask i j k :=
    ⟨ij,jk,ik.symm,h i (by simp) j (by simp) ij,h j (by simp) k (by simp) jk,
      h k (by simp) i (by simp) ik.symm⟩
  exact A.cycle_tile hy cap cy (A.empty_cycle hy cap sep nt cy)
end
end T31.CaseGeometry.Faceted

-- The local theorem audit includes private lemmas.
