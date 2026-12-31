module
public import T31.FanEdge

@[expose] public section

/-! P5. Double counts using actual tiles, before the identification with
3-cliques. These are also useful for adjacent degree-4 vertices in P6. -/
namespace T31.CaseGeometry.Faceted
open Finset
noncomputable section
variable {Y : Config} (A : Faceted Y)

def star (i : Label) := A.tiles.filter (i ∈ ·)
def tips (i j : Label) := univ.filter (fun k => ({i,j,k} : Finset Label) ∈ A.tiles)

theorem mem_star (i : Label) (t : Finset Label) : t ∈ A.star i ↔ t ∈ A.tiles ∧ i ∈ t :=
  mem_filter

theorem mem_tips (i j k : Label) : k ∈ A.tips i j ↔ {i,j,k} ∈ A.tiles := by simp [tips]

theorem star_inter (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h)
    {i j : Label} (e : A.Edge i j) : (A.star i ∩ A.star j).card = 2 := by
  let f (k : Label) : Finset Label := {i,j,k}
  have eq : A.star i ∩ A.star j = (A.tips i j).image f := by
    ext t
    rw [mem_inter,mem_star,mem_star,mem_image]
    constructor
    · rintro ⟨⟨ht,hi⟩,_,hj⟩
      obtain ⟨k,_,_,rfl⟩ := third_of_tile (A.tile_card ht) ((A.edge ..).mp e).1 hi hj
      exact ⟨k,(A.mem_tips ..).mpr ht,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      have m := (A.mem_tips ..).mp hk
      exact ⟨⟨m,by simp [f]⟩,m,by simp [f]⟩
  have inj : Set.InjOn f ↑(A.tips i j) := by
    intro k hk l _ eq
    obtain ⟨_,ik,jk⟩ := tile_ne A ((A.mem_tips ..).mp hk)
    have mem : k ∈ f l := eq ▸ (show k ∈ f k by simp [f])
    simpa [f,ik.symm,jk.symm] using mem
  rw [eq,card_image_of_injOn inj]
  exact A.two_tiles hy hh cap i j e

theorem degree_three (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h) (i : Label) :
    3 ≤ (A.neighbors i).card := by
  obtain ⟨j,hj⟩ := A.neighbors_nonempty hy hh cap i
  have e := (A.neighbor_iff ..).mp hj
  have sub : A.tips i j ⊆ (A.neighbors i).erase j := by
    intro k hk
    have t := (A.mem_tips ..).mp hk
    obtain ⟨_,ik,jk⟩ := tile_ne A t
    exact mem_erase.mpr ⟨jk.symm,(A.neighbor_iff ..).mpr ((A.edge ..).mpr ⟨ik,_,t,by simp,by simp⟩)⟩
  have s := card_le_card sub
  rw [card_erase_of_mem hj,show (A.tips i j).card = 2 from A.two_tiles hy hh cap i j e] at s
  omega

theorem star_card (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h) (i : Label) :
    (A.star i).card = (A.neighbors i).card := by
  have row (j : Label) (hj : j ∈ A.neighbors i) :
      ∑ t ∈ A.star i, (if j ∈ t then 1 else 0 : ℕ) = 2 := by
    have eq : (A.star i).filter (j ∈ ·) = A.star i ∩ A.star j := by
      ext t; simp only [mem_filter,mem_inter,mem_star]; tauto
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]
    exact A.star_inter hy hh cap ((A.neighbor_iff ..).mp hj)
  have col (t) (ht : t ∈ A.star i) :
      ∑ j ∈ A.neighbors i, (if j ∈ t then 1 else 0 : ℕ) = 2 := by
    obtain ⟨s,m⟩ := (A.mem_star ..).mp ht
    have eq : (A.neighbors i).filter (· ∈ t) = t.erase i := by
      ext j
      rw [mem_filter,mem_erase,A.neighbor_iff,A.edge]
      exact ⟨fun h => ⟨h.1.1.symm,h.2⟩,fun h => ⟨⟨h.1.symm,t,s,m,h.2⟩,h.2⟩⟩
    rw [← sum_filter,eq,sum_const,card_erase_of_mem m,A.tile_card s];rfl
  have e := sum_congr (rfl : A.neighbors i = A.neighbors i) row
  rw [sum_comm,sum_congr rfl col,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at e
  omega

theorem two_stars (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h) (cap : Cap Y h)
    {i j : Label} (e : A.Edge i j) :
    (A.star i ∪ A.star j).card + 2 = (A.neighbors i).card + (A.neighbors j).card := by
  simpa only [A.star_inter hy hh cap e, A.star_card hy hh cap] using
    card_union_add_card_inter (A.star i) (A.star j)
end
end T31.CaseGeometry.Faceted

-- The local theorem audit includes private lemmas.
