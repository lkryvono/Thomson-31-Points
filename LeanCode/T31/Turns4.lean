module
public import T31.Dart4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Finset Cert CaseGeometry
noncomputable section

def vertexPrice (Y : Config) (h : Label → ℝ) (e : Pair31) (i : Label) :=
  h i * angle (product Y e.1 e.2) (product Y i e.1) (product Y i e.2)

variable {Y : Config} {A : Faceted Y} {k l : Pair31 → Label}

def Flags (A : Faceted Y) (k l : Pair31 → Label) :=
  ∀ e ∈ A.edges, k e ≠ l e ∧ {e.1,e.2,k e} ∈ A.tiles ∧ {e.1,e.2,l e} ∈ A.tiles

theorem flag_set (hg : Ready31 A) (p : Flags A k l) (e : Pair31) (he : e ∈ A.edges) :
    (univ.filter fun i => triangle A.mask e.1 e.2 i) = {k e,l e} := by
  obtain ⟨ne,t,s⟩ := p _ he
  have n := A.two_incident hg.geo.admiss (by norm_num : (0:ℝ)≤0.845)
    hg.geo.cap hg.geo.facial e.1 e.2 ((T31.Face.edge_mem A _).mp he).2
  symm
  apply eq_of_subset_of_card_le _ (by rw [n,card_pair ne])
  intro i hi
  obtain rfl|rfl := mem_insert.mp hi |>.imp_right mem_singleton.mp
  · obtain ⟨a,b,c⟩ := tile_ne A t
    exact mem_filter.mpr ⟨mem_univ _,A.tile_triangle a b c t⟩
  obtain ⟨a,b,c⟩ := tile_ne A s
  exact mem_filter.mpr ⟨mem_univ _,A.tile_triangle a b c s⟩

theorem tri_rev (A : Faceted Y) (i j k : Label) :
    triangle A.mask j k i ↔ triangle A.mask i j k := by
  unfold triangle
  tauto

theorem pay_for (hg : Ready31 A) (p : Flags A k l) (h : Label → ℝ) (e : Pair31) :
    (if e.1<e.2 ∧ adjacent A.mask e.1 e.2 = true then vertexPrice Y h e (k e) + vertexPrice Y h e (l e) else 0) =
    ∑ i, if e.1<e.2 ∧ triangle A.mask i e.1 e.2 then vertexPrice Y h e i else 0 := by
  split
  · rename_i he
    have e1 := (T31.Face.edge_mem A e).mpr he
    have n := (p _ e1).1
    simp only [he.1,true_and,← tri_rev A _ e.1 e.2]
    rw [← sum_filter,flag_set hg p _ e1,sum_pair n]
  rename_i hn
  symm
  refine sum_eq_zero fun i _ => if_neg (fun hi => hn ⟨hi.1,?_⟩)
  exact ((tri_rev A i e.1 e.2).mpr hi.2).2.2.2.1

theorem angle_sum_edges (hg : Ready31 A) (p : Flags A k l) (h : Label → ℝ) :
    ∑ e ∈ A.edges, (vertexPrice Y h e (k e) + vertexPrice Y h e (l e)) =
      ∑ i, h i * spherical A i := by
  have eq : A.edges = univ.filter (fun e : Pair31 => e.1<e.2 ∧ adjacent A.mask e.1 e.2 = true) := by
    ext e
    simp only [T31.Face.edge_mem,mem_filter,mem_univ,true_and]
    rfl
  rw [eq,sum_filter]
  change ∑ e : Pair31, (if e.1<e.2 ∧ adjacent A.mask e.1 e.2 = true then
    vertexPrice Y h e (k e) + vertexPrice Y h e (l e) else 0) = _
  simp_rw [pay_for hg p h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,spherical,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun m _ => by simp only [vertexPrice,mul_ite,mul_zero]
end
end T31.One
