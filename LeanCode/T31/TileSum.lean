module
public import T31.Star

@[expose] public section

/-! Sum over an arbitrary family of triples by unoriented edges. -/
namespace T31.TileSum
open CaseGeometry Finset
noncomputable section

abbrev Pair := Label × Label
abbrev Tri := Finset Label
abbrev Tiles := Finset Tri
abbrev pairs := Faceted.pairs

theorem mem_pairs (e : Pair) : e ∈ pairs ↔ e.1 < e.2 := by simp [pairs,Faceted.pairs]

theorem sorted {t : Tri} (h : t.card = 3) : ∃ i j k, i < j ∧ j < k ∧ t = {i,j,k} := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne ij with a|a <;> rcases lt_or_gt_of_ne ik with b|b <;>
    rcases lt_or_gt_of_ne jk with c|c
  all_goals first | omega | exact ⟨i,j,k,a,c,rfl⟩ |
    exact ⟨j,i,k,a,b,by ext;simp;tauto⟩ | exact ⟨k,i,j,b,a,by ext;simp;tauto⟩ |
    exact ⟨k,j,i,c,a,by ext;simp;tauto⟩ | exact ⟨j,k,i,c,b,by ext;simp;tauto⟩ |
    exact ⟨i,k,j,b,c,by ext;simp;tauto⟩

theorem pair_sub {i j k a b : Label} (ij : i < j) (jk : j < k) (ab : a < b)
    (ha : a ∈ ({i,j,k} : Tri)) (hb : b ∈ ({i,j,k} : Tri)) :
    (a,b) ∈ ({(i,j),(i,k),(j,k)} : Finset Pair) := by
  simp only [mem_insert,mem_singleton] at ha hb
  have ik := ij.trans jk
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
    first | exact (lt_irrefl _ ab).elim | exact (lt_asymm ab ij).elim |
      exact (lt_asymm ab jk).elim | exact (lt_asymm ab ik).elim | simp

variable {R : Type} [AddCommMonoid R] (F : Tiles) (f : Label → Label → Label → R)

def tips (e : Pair) := univ.filter (fun k => ({e.1,e.2,k} : Tri) ∈ F)
def inc (t : Tri) (e : Pair) :=
  ∑ k ∈ tips F e, if ({e.1,e.2,k} : Tri) = t then f e.1 e.2 k else 0
def total (t : Tri) := ∑ e ∈ pairs, inc F f t e

theorem mem_tips (e : Pair) (k) : k ∈ tips F e ↔ {e.1,e.2,k} ∈ F := by simp [tips]

theorem collect : ∑ t ∈ F, total F f t = ∑ e ∈ pairs, ∑ k ∈ tips F e, f e.1 e.2 k := by
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold inc
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp [(mem_tips ..).mp hk]

theorem single {i j k : Label} (ik : i ≠ k) (jk : j ≠ k) (ht : {i,j,k} ∈ F) :
    inc F f {i,j,k} (i,j) = f i j k := by
  change (∑ z ∈ tips F (i,j), if ({i,j,z} : Tri) = {i,j,k} then f i j z else 0) = _
  rw [sum_eq_single k]
  · simp
  · intro z _ h
    apply if_neg
    intro eq
    have mem : k ∈ ({i,j,z}: Tri) := eq.symm ▸ by simp
    simp [ik.symm,jk.symm,h.symm] at mem
  · intro hn
    exact (hn ((mem_tips ..).mpr ht)).elim

theorem eval {i j k : Label} (ij : i < j) (jk : j < k) (ht : {i,j,k} ∈ F) :
    total F f {i,j,k} = f i j k + (f i k j + f j k i) := by
  have ik := ij.trans jk
  let S : Finset Pair := {(i,j),(i,k),(j,k)}
  have sub : S ⊆ pairs := by
    intro e he
    simp only [S,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl <;> apply (mem_pairs _).mpr <;> assumption
  have small : (∑ e ∈ S, inc F f {i,j,k} e) = total F f {i,j,k} := by
    apply sum_subset sub
    rintro ⟨a,b⟩ he hn
    apply sum_eq_zero
    intro z _
    apply if_neg
    intro eq
    change ({a,b,z}:Tri) = {i,j,k} at eq
    have ha : a ∈ ({i,j,k}:Tri) := eq ▸ mem_insert_self _ _
    have hb : b ∈ ({i,j,k}:Tri) := eq ▸ by simp
    exact hn (pair_sub ij jk ((mem_pairs _).mp he) ha hb)
  have sw : ({i,k,j}:Tri) = {i,j,k} := by ext; simp;tauto
  have rt : ({j,k,i}:Tri) = {i,j,k} := by ext; simp;tauto
  have h2 := single F f ij.ne jk.ne.symm (sw.symm ▸ ht)
  have h3 := single F f ij.ne.symm ik.ne.symm (rt.symm ▸ ht)
  rw [sw] at h2
  rw [rt] at h3
  rw [←small,show S = {(i,j),(i,k),(j,k)} from rfl,sum_insert (by simp [ij.ne,jk.ne]),
    sum_pair (by simp [ij.ne]),single F f ik.ne jk.ne ht,h2,h3]
end
end T31.TileSum

-- The local theorem audit includes private lemmas.
