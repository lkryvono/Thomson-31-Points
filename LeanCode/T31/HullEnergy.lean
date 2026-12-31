module
public import T31.ChargeSum

@[expose] public section

/-! P9. Collect the energy inequality into the sum over actual triangular tiles.
For any i < j < k the summand is F of the three chord lengths. -/
namespace T31.Face.Price
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {Y : Config} (A : Faceted Y) (p : Price)

def incidence (t : Finset Label) (e : Pair) :=
  ∑ k ∈ A.common e.1 e.2, if ({e.1,e.2,k} : Finset Label) = t then p.sidePart Y e k else 0
def tileValue (t : Finset Label) := ∑ e ∈ A.edges, p.incidence A t e

theorem collect_tiles (g : Geometry A) :
    ∑ t ∈ A.tiles, p.tileValue A t = ∑ e ∈ A.edges, p.edgeTotal A e := by
  unfold tileValue
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold incidence
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  have h := g.facial (triangle_in_faces A.mask_sym ((A.incident_labels ..).mp hk))
  simp [h]

theorem single_incidence {i j k : Label} (ht : {i,j,k} ∈ A.tiles) :
    p.incidence A {i,j,k} (i,j) = p.sidePart Y (i,j) k := by
  obtain ⟨ij,ik,jk⟩ := tile_ne A ht
  change (∑ z ∈ A.common i j, if ({i,j,z} : Finset Label) = {i,j,k}
    then p.sidePart Y (i,j) z else 0) = _
  rw [sum_eq_single k]
  · simp
  · intro z _ h
    apply if_neg
    intro eq
    have mem : k ∈ ({i,j,z}:Finset Label) := eq.symm ▸ by simp
    simp [ik.symm,jk.symm,h.symm] at mem
  · intro hn
    exact (hn ((A.incident_labels ..).mpr (A.tile_triangle ij ik jk ht))).elim

theorem tile_sorted {i j k : Label} (ij : i < j) (jk : j < k) (ht : {i,j,k} ∈ A.tiles) :
    p.tileValue A {i,j,k} = p.F (chord Y i j) (chord Y i k) (chord Y j k) := by
  have ik := ij.trans jk
  have tri := A.tile_triangle ij.ne ik.ne jk.ne ht
  let S : Finset Pair := {(i,j),(i,k),(j,k)}
  have sub : S ⊆ A.edges := by
    intro e he
    simp only [S,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact (edge_mem ..).mpr ⟨ij,tri.2.2.2.1⟩
    · exact (edge_mem ..).mpr ⟨ik,(A.mask_sym ..).trans tri.2.2.2.2.2⟩
    · exact (edge_mem ..).mpr ⟨jk,tri.2.2.2.2.1⟩
  have small : (∑ e ∈ S, p.incidence A {i,j,k} e) = p.tileValue A {i,j,k} := by
    apply sum_subset sub
    rintro ⟨a,b⟩ he hn
    have ab : a < b := ((edge_mem ..).mp he).1
    apply sum_eq_zero
    intro z _
    apply if_neg
    intro eq
    change ({a,b,z}:Finset Label) = {i,j,k} at eq
    have ha : a ∈ ({i,j,k}:Finset Label) := eq ▸ mem_insert_self _ _
    have hb : b ∈ ({i,j,k}:Finset Label) := eq ▸ by simp
    simp only [mem_insert,mem_singleton] at ha hb
    apply hn
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | exact (lt_irrefl _ ab).elim | exact (lt_asymm ab ij).elim |
        exact (lt_asymm ab jk).elim | exact (lt_asymm ab ik).elim | simp [S]
  have swap : ({i,k,j}:Finset Label) = {i,j,k} := by ext; simp;tauto
  have rot : ({j,k,i}:Finset Label) = {i,j,k} := by ext; simp;tauto
  have h2 := p.single_incidence A (i:=i) (j:=k) (k:=j) (swap.symm ▸ ht)
  have h3 := p.single_incidence A (i:=j) (j:=k) (k:=i) (rot.symm ▸ ht)
  rw [swap] at h2
  rw [rot] at h3
  rw [←small,show S = {(i,j),(i,k),(j,k)} from rfl,sum_insert (by simp [ij.ne,jk.ne]),
    sum_pair (by simp [ij.ne]),p.single_incidence A ht,h2,h3]
  simp only [sidePart,F,chord,norm_sub_rev (Y k) (Y j),norm_sub_rev (Y k) (Y i),
    norm_sub_rev (Y j) (Y i)]
  rw [p.part_symm ‖Y i - Y k‖ ‖Y i - Y j‖ ‖Y j - Y k‖,add_assoc]

theorem all_residual (hy : admissible Y) :
    p.base + ∑ e ∈ Pairs, p.residual Y e ≤ energy Y ↔
      p.base ≤ T31.pairs (fun i j => p.H ⟪Y i, Y j⟫) := by
  have eq : energy Y = T31.pairs (fun i j => p.H ⟪Y i, Y j⟫) + ∑ e ∈ Pairs, p.residual Y e := by
    rw [energy_eq_pairs]
    have r : ∑ e ∈ Pairs, p.residual Y e = T31.pairs (fun i j => p.residual Y (i,j)) := by
      simp only [Pairs,Faceted.pairs,sum_filter,Fintype.sum_prod_type,T31.pairs]
    rw [r,← pairs_add]
    apply congrArg T31.pairs
    funext i j
    simp only [residual,rem,chord,inner_eq_chord hy.2,add_sub_cancel]
  rw [eq,add_le_add_iff_right]

/-- The one-hull energy inequality with an unordered-pair normalization. -/
theorem hull_bound (g : Geometry A) (hp : p.Valid) :
    p.base + ∑ t ∈ A.tiles, p.tileValue A t ≤ energy Y := by
  apply le_trans _ ((p.all_residual g.admiss).mpr (p.harmonic_base hp g.admiss))
  apply add_le_add_right
  rw [p.collect_tiles A g]
  have pay := p.total_charge A g hp
  unfold extra at pay
  rw [sum_sub_distrib] at pay
  have s : A.edges ⊆ Pairs := filter_subset _ _
  rw [← sum_sdiff s]
  exact sub_le_iff_le_add.mp pay

end
end T31.Face.Price

-- The local theorem audit includes private lemmas.
