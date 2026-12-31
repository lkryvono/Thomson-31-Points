module
public import T31.R6.Expose
public import T31.R6.Assembly

@[expose] public section

namespace T31
namespace Neighbor
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {Y : Config} {A : Faceted Y} {i j k : Label}

theorem ordered (hy : minimizes Y) (b : Bounds31 Y) (g : Ready31 A)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (d : chord Y i j ≤ 1.049)
    (near : chord Y i k ≤ chord Y j k)
    (h : ⟪Y i+Y j,Y i⟫ ≤ ⟪Y i+Y j,Y k⟫)
    (top : ∀ l, i ≠ l → j ≠ l → ⟪Y i+Y j,Y l⟫ ≤ ⟪Y i+Y j,Y k⟫) :
    ∃ z, A.Edge i z ∧ A.Edge j z := by
  by_contra miss
  obtain ⟨f,px,py,bx,by1,cx,cy,cz,eq⟩ := make_chart _ _ (Y k) (hy.1.2 i) (hy.1.2 j)
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.1.ne ij))) d
  have pos : Position A i j f := ⟨hy,b.sep,g.geo.contact,miss,px,py,bx,by1,cx,cy⟩
  have pk : 0 ≤ f.p (Y k) := nonneg_of_mul_nonneg_right
    (by rw [← eq]; exact sub_nonneg.mpr h) (by linarith [f.pos] : 0 < 2*f.d)
  have bd := pos.inside ik jk pk
  have close : chord Y i k ≤ 0.853 := by
    have e := pow_le_pow_left₀ (show 0 ≤ chord Y i k from norm_nonneg _) near 2
    nlinarith only [pos.di k,pos.dj k,e,f.hi,mul_nonneg f.pos.le pk]
  have neg : f.b (Y k) < 0 := by
    have e := pow_le_pow_left₀ (show 0 ≤ chord Y i k from norm_nonneg _) near 2
    have l : f.b (Y k) ≤ 0 := le_of_mul_le_mul_left (by linarith only [pos.di k,pos.dj k,e]) f.pos
    rw [← neg_pos,← abs_of_nonpos l]
    linarith [bd.bl]
  have m : ∀ l, i ≠ l → j ≠ l → f.p (Y l) ≤ f.p (Y k) := by
    intro l il jl
    apply le_of_mul_le_mul_left _ (show 0 < 2*f.d by linarith [f.pos])
    rw [← eq,← eq]
    linarith only [top l il jl]
  exact miss ⟨k,pos.close i k ik close,expose pos b.cap ij ik jk pk neg cz m⟩

theorem common1049 (hy : minimizes Y) (b : Bounds31 Y) (g : Ready31 A) (ij : i ≠ j)
    (d : chord Y i j ≤ 1.049) : ∃ k, A.Edge i k ∧ A.Edge j k := by
  by_cases e : A.Edge i j
  · obtain ⟨_,s,hs,hi,hj⟩ := (A.edge ..).mp e
    obtain ⟨l,il,jl,rfl⟩ := third_of_tile (A.tile_card hs) ij hi hj
    exact ⟨l,(A.edge ..).mpr ⟨il,_,hs,hi,by simp⟩,(A.edge ..).mpr ⟨jl,_,hs,hj,by simp⟩⟩
  have ne : (({i,j} : Finset Label)ᶜ).Nonempty :=
    card_pos.mp (by rw [Two.others_card ij];decide)
  obtain ⟨k,hk,h⟩ := exists_max_image _ (fun l => ⟪Y i+Y j,Y l⟫) ne
  have top (l) (il : i ≠ l) (jl : j ≠ l) : ⟪Y i+Y j,Y l⟫ ≤ ⟪Y i+Y j,Y k⟫ :=
    h l (by simp [Ne.symm il,Ne.symm jl])
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at hk
  have yy : ⟪Y i+Y j,Y j⟫ = ⟪Y i+Y j,Y i⟫ := by
    simp only [inner_add_left,real_inner_self_eq_norm_sq,hy.1.2,real_inner_comm (Y i) (Y j)]
    ring
  have mid : ⟪Y i+Y j,Y i⟫ ≤ ⟪Y i+Y j,Y k⟫ := by
    by_contra! p
    exact e (Two.edge_of_exposed hy.1 A (by norm_num : (0:ℝ) ≤ 0.845) b.cap ij rfl yy
      (fun z zi zj => (top z zi.symm zj.symm).trans_lt p))
  rcases le_total (chord Y i k) (chord Y j k) with l|l
  · exact ordered hy b g ij (Ne.symm hk.1) (Ne.symm hk.2) d l mid top
  obtain ⟨w,a,c⟩ := ordered hy b g ij.symm (Ne.symm hk.2) (Ne.symm hk.1) (by
    unfold chord; rw [norm_sub_rev];exact d) l (by rw [add_comm,yy]; exact mid)
      (by rw [add_comm]; exact fun z zj zi => top z zi zj)
  exact ⟨w,c,a⟩
end
end Neighbor

theorem common_for_classify : Assembly.Common := by
  intro Y A hy b g i j ij _ none
  exact le_of_not_gt fun h => none (Neighbor.common1049 hy b g ij h.le)
end T31
