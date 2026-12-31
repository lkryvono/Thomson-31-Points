module
public import T31.Geometry31

@[expose] public section
namespace T31.Corners
open Finset Face CaseGeometry
noncomputable section
set_option maxHeartbeats 600000
abbrev Cost := Label → Label → Label → ℝ
variable {Y : Config} (f : Cost) (A : Faceted Y)
def incidence (t : Finset Label) (e : Pair) :=
  ∑ k ∈ A.common e.1 e.2, if ({e.1,e.2,k} : Finset Label) = t then f k e.1 e.2 else 0
def bill (t : Finset Label) := ∑ e ∈ A.edges, incidence f A t e

theorem collect_tiles (g : Geometry A) :
    ∑ t ∈ A.tiles, bill f A t = ∑ e ∈ A.edges, ∑ z ∈ A.common e.1 e.2, f z e.1 e.2 := by
  unfold bill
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
    incidence f A {i,j,k} (i,j) = f k i j := by
  obtain ⟨ij,ik,jk⟩ := tile_ne A ht
  change (∑ z ∈ A.common i j, if ({i,j,z} : Finset Label) = {i,j,k}
    then f z i j else 0) = _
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
    bill f A {i,j,k} = f k i j + f j i k + f i j k := by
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
  have small : (∑ e ∈ S, incidence f A {i,j,k} e) = bill f A {i,j,k} := by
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
  have h2 := single_incidence f A (i:=i) (j:=k) (k:=j) (swap.symm ▸ ht)
  have h3 := single_incidence f A (i:=j) (j:=k) (k:=i) (rot.symm ▸ ht)
  rw [swap] at h2
  rw [rot] at h3
  rw [←small,show S = {(i,j),(i,k),(j,k)} from rfl,sum_insert (by simp [ij.ne,jk.ne]),
    sum_pair (by simp [ij.ne]),single_incidence f A ht,h2,h3]

  ring

def Symm := ∀ i j k, f i j k = f i k j

theorem at_tile (hf : Symm f) {i j k : Label} (ht : {i,j,k} ∈ A.tiles) :
    bill f A {i,j,k} = f i j k + f j k i + f k i j := by
  obtain ⟨ij,ik,jk⟩ := tile_ne A ht
  have b (x y z : Label) (xy : x < y) (yz : y < z) (e : ({x,y,z} : Finset Label) = {i,j,k}) :
      bill f A {i,j,k} = f z x y + f y x z + f x y z := by
    have t : {x,y,z} ∈ A.tiles := by rwa [e]
    rw [← e,tile_sorted f A xy yz t]
  rcases ij.lt_or_gt with ij | ji
  · rcases jk.lt_or_gt with jk | kj
    · rw [b _ _ _ ij jk rfl,hf j i k];ring
    · rcases ik.lt_or_gt with ik | ki
      · rw [b _ _ _ ik kj (by ext; simp;tauto),hf i k j,hf j i k];ring
      · rw [b _ _ _ ki ij (by ext; simp;tauto),hf i k j];ring
  · rcases ik.lt_or_gt with ik | ki
    · rw [b _ _ _ ji ik (by ext; simp;tauto),hf k j i,hf j i k];ring
    · rcases jk.lt_or_gt with jk | kj
      · rw [b _ _ _ jk ki (by ext; simp;tauto),hf k j i];ring
      · rw [b _ _ _ kj ji (by ext; simp;tauto),hf k j i,hf i k j]

theorem by_center (g : Geometry A) :
    ∑ t ∈ A.tiles, bill f A t =
      ∑ z, ∑ i, ∑ j, if i < j ∧ triangle A.mask z i j then f z i j else 0 := by
  rw [collect_tiles f A g]
  unfold Faceted.common
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [Faceted.edges,Faceted.pairs,sum_filter,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have rot : triangle A.mask i j z ↔ triangle A.mask z i j := by unfold triangle; tauto
  by_cases a : i < j
  · by_cases b : triangle A.mask i j z
    · simp [a,b,rot.mp b,b.2.2.2.1]
    · simp [a,b,← rot]
  · simp [a]

def ang (Y : Config) (i j k : Label) :=
  angle (product Y j k) (product Y i j) (product Y i k)

theorem weighted (g : Geometry A) (w : Label → ℝ) :
    ∑ t ∈ A.tiles, bill (fun i j k => w i * ang Y i j k) A t = (∑ i, w i) * (2 * Real.pi) := by
  rw [by_center _ A g,sum_mul]
  apply sum_congr rfl
  intro z _
  rw [← A.angle_sum g.admiss (by norm_num) g.cap g.facial z,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  simp [ang,mul_ite]
end
end T31.Corners

-- The local theorem audit includes private lemmas.
