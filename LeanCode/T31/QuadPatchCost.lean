module
public import T31.QuadOutside

@[expose] public section
noncomputable section
namespace T31.Quad
open Finset Face CaseGeometry CaseGeometry.Faceted CaseGeometry.Faceted.FourRing
variable {Y : Config} {A : Faceted Y} {i j : Label} (R : A.FourRing i j) {f : E → Tri}

theorem core_eq (g : Geometry A) :
    core A i j = ({{i,j,R.k},{i,j,R.l}} : Finset Tri) := by
  have ne : ({i,j,R.k}:Tri) ≠ {i,j,R.l} := by
    intro e
    have mem : R.k ∈ ({i,j,R.l}:Tri) := by rw [← e];simp
    simp [R.ik.ne.symm,R.jk.ne.symm,R.kl] at mem
  symm
  apply eq_of_subset_of_card_le
  · have u := R.ij.tile g.facial R.ik R.jk
    have v := R.ij.tile g.facial R.il R.jl
    simp [core,subset_iff,mem_star,u,v]
  rw [core,A.star_inter g.admiss (by norm_num) g.cap R.ij,card_pair ne]

def give (e : E) := spoke Y e.1 (R.tip e.2)
theorem core_sum (H : Proof) (g : Geometry A) :
    2 * rd kind0.L + ∑ e ∈ R.rim, give R e ≤ ∑ t ∈ core A i j, billR R t := by
  have h := cent R H g (R.ij.tile g.facial R.ik R.jk)
  have l := cent R H g (R.ij.tile g.facial R.il R.jl)
  have ne : ({i,j,R.k}:Tri) ≠ {i,j,R.l} := by
    intro e
    have mem : R.k ∈ ({i,j,R.l}:Tri) := by rw [← e];simp
    simp [R.ik.ne.symm,R.jk.ne.symm,R.kl] at mem
  rw [core_eq R g,sum_pair ne,FourRing.rim,sum_product,sum_pair R.kl,sum_pair R.uv,sum_pair R.uv]
  simp only [give,FourRing.tip,if_true,if_neg R.uv.symm]
  linarith only [h,l]

theorem border_sum (H : Proof) (g : Geometry A) (p : R.Patch f) :
    4*rd kind1.L - (∑ e ∈ R.rim, give R e) + (∑ e ∈ R.rim, transfer Y e.1 e.2) ≤
    ∑ t ∈ border A i j, billR R t := by
  have inj := R.injective R.front (fun e h => ⟨R.front_tile g.facial h,by simp [FourRing.front],by simp [FourRing.front]⟩)
  rw [← p.fronts,sum_image inj]
  have h : (∑ e ∈ R.rim, (rd kind1.L - give R e + transfer Y e.1 e.2)) ≤
      ∑ e ∈ R.rim, billR R (R.front e) := by
    refine sum_le_sum ?_
    rintro ⟨x,y⟩ he
    exact front R H g he
  rw [sum_add_distrib,sum_sub_distrib,sum_const,R.rim_card,nsmul_eq_mul] at h
  push_cast at h
  exact h

theorem back_sum (H : Proof) (g : Geometry A) (p : R.Patch f) :
    4 * rd kind3.L - (∑ e ∈ R.rim, transfer Y e.1 e.2) ≤
    ∑ t ∈ R.rim.image f, billR R t := by
  rw [sum_image (inj_back R p)]
  have h : (∑ e ∈ R.rim, (rd kind3.L - transfer Y e.1 e.2)) ≤
      ∑ e ∈ R.rim, billR R (f e) := by
    refine sum_le_sum ?_
    rintro ⟨x,y⟩ he
    exact behind R H g p he
  rw [sum_sub_distrib,sum_const,R.rim_card,nsmul_eq_mul] at h
  push_cast at h
  exact h

theorem patch_sum (H : Proof) (g : Geometry A) (p : R.Patch f) :
    2*rd kind0.L + 4*rd kind1.L + 48*rd kind2.L + 4*rd kind3.L ≤
    ∑ t ∈ A.tiles, billR R t := by
  have c := core_sum R H g
  have b := border_sum R H g p
  have a := back_sum R H g p
  have d := sum_le_sum (s:=ordinary A i j (R.rim.image f)) (fun t ht => usual R H g p ht)
  rw [sum_const,p.n₂,nsmul_eq_mul] at d
  push_cast at d
  have sub : core A i j ⊆ inside A i j := fun _ h => mem_union.mpr (.inl (mem_inter.mp h).1)
  have sub' : inside A i j ⊆ A.tiles := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [← sum_sdiff sub',← sum_sdiff p.backs,← sum_sdiff sub]
  unfold border at b
  unfold ordinary at d
  linarith only [a,b,c,d]
end T31.Quad

-- The local theorem audit includes private lemmas.
