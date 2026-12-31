module
public import T31.FourRing

@[expose] public section

/-! Each of the four boundary edges has a prescribed interior triangle
and a distinct exterior triangle. No restriction on repeated exterior tips. -/
namespace T31.CaseGeometry.Faceted.FourRing
open Finset
noncomputable section
variable {Y : Config} {A : Faceted Y} {i j : Label} (R : A.FourRing i j)

abbrev E := Label × Label
abbrev Tri := Finset Label

def rim : Finset E := ({R.k,R.l} : Tri) ×ˢ ({R.u,R.v} : Tri)
def tip (y : Label) := if y = R.u then i else j
def front (e : E) : Tri := {e.1,e.2,R.tip e.2}

theorem mem_rim (e : E) : e ∈ R.rim ↔
    (e.1 = R.k ∨ e.1 = R.l) ∧ (e.2 = R.u ∨ e.2 = R.v) := by simp [rim]

theorem rim_card : R.rim.card = 4 := by simp [rim,R.kl,R.uv]

theorem front_tile (fac : faces A.mask ⊆ A.tiles) {e : E} (h : e ∈ R.rim) : R.front e ∈ A.tiles := by
  obtain ⟨x,y⟩ := e
  rw [mem_rim] at h
  change (x=R.k ∨ x=R.l) ∧ (y=R.u ∨ y=R.v) at h
  unfold front
  simp only [tip]
  rcases h with ⟨rfl|rfl,rfl|rfl⟩ <;> simp only [if_pos rfl,if_neg R.uv.symm]
  · exact R.ku.tile fac R.ik.rev R.iu.rev
  · exact R.kv.tile fac R.jk.rev R.jv.rev
  · exact R.lu.tile fac R.il.rev R.iu.rev
  · exact R.lv.tile fac R.jl.rev R.jv.rev

theorem on_front {e : E} (h : e ∈ R.rim) :
    (i ∈ R.front e ∧ j ∉ R.front e) ∨ (i ∉ R.front e ∧ j ∈ R.front e) := by
  obtain ⟨x,y⟩ := e
  obtain ⟨a,b⟩ := (R.mem_rim _).mp h
  change x=R.k ∨ x=R.l at a
  change y=R.u ∨ y=R.v at b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    simp [front,tip,R.uv.symm,R.ij.ne,R.ij.ne.symm,R.ik.ne,R.il.ne,R.iv,R.jk.ne,R.jl.ne,R.ju]

theorem back (hy : admissible Y) (cap : Cap Y 0.845) (fac : faces A.mask ⊆ A.tiles)
    (e : E) (h : e ∈ R.rim) :
    ∃ t ∈ A.tiles, e.1 ∈ t ∧ e.2 ∈ t ∧ i ∉ t ∧ j ∉ t := by
  have t := R.front_tile fac h
  change ({e.1,e.2,R.tip e.2}:Tri) ∈ A.tiles at t
  obtain ⟨a,b,c⟩ := tile_ne A t
  obtain ⟨w,_,_,nw,s,_⟩ := A.other_side hy (by norm_num) cap t a b c
  refine ⟨_,s,by simp,by simp,?_⟩
  have n := on_edge'' s
  have f := (R.mem_rim _).mp h
  have xi : i ≠ e.1 := by rcases f.1 with h|h <;> rw [h];exact R.ik.ne;exact R.il.ne
  have xj : j ≠ e.1 := by rcases f.1 with h|h <;> rw [h];exact R.jk.ne;exact R.jl.ne
  rcases f.2 with y|y
  · rw [tip,if_pos y] at nw
    have q : j ≠ w := fun eq => R.nju (by rw [← y,eq];exact n.rev)
    simp [y,nw,q,xi,xj,R.iu.ne,R.ju]
  · rw [tip,y,if_neg R.uv.symm] at nw
    have q : i ≠ w := fun eq => R.niv (by rw [← y,eq];exact n.rev)
    simp [y,nw,q,xi,xj,R.jv.ne,R.iv]

theorem injective (f : E → Tri)
    (h : ∀ e ∈ R.rim, f e ∈ A.tiles ∧ e.1 ∈ f e ∧ e.2 ∈ f e) : Set.InjOn f ↑R.rim := by
  intro e he g hg eq
  obtain ⟨t,a,b⟩ := h e he
  obtain ⟨_,c,d⟩ := h g hg
  rw [← eq] at c d
  have ne {x y : Label} (xy : x ≠ y) (m : ¬ A.Edge x y) (hx : x ∈ f e) (hy : y ∈ f e) :=
    m ((A.edge ..).mpr ⟨xy,_,t,hx,hy⟩)
  obtain ⟨u,v⟩ := (R.mem_rim _).mp he
  obtain ⟨p,q⟩ := (R.mem_rim _).mp hg
  apply Prod.ext
  · rcases u with h|h <;> rcases p with l|l <;> rw [h] at a ⊢ <;> rw [l] at c ⊢
    · exact (ne R.kl R.nkl a c).elim
    · exact (ne R.kl R.nkl c a).elim
  · rcases v with h|h <;> rcases q with l|l <;> rw [h] at b ⊢ <;> rw [l] at d ⊢
    · exact (ne R.uv R.nuv b d).elim
    · exact (ne R.uv R.nuv d b).elim
end
end T31.CaseGeometry.Faceted.FourRing

-- The local theorem audit includes private lemmas.
