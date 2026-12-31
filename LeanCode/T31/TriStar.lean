module
public import T31.Geometry31

@[expose] public section
namespace T31.Fan
open Finset CaseGeometry CaseGeometry.Faceted
open scoped RealInnerProductSpace
variable {Y : Config} (A : Faceted Y)
theorem three_tiles (hy : admissible Y) (cap : Cap Y 0.845)
    (l : Label) (deg : (A.neighbors l).card = 3) :
    ∃ i j k, A.neighbors l = {i,j,k} ∧ {l,i,j} ∈ A.tiles ∧ {l,j,k} ∈ A.tiles ∧ {l,k,i} ∈ A.tiles := by
  have pair (i j : Label) (ei : i ∈ A.neighbors l) (ej : j ∈ A.neighbors l) (ij : i ≠ j) :
      {l,i,j} ∈ A.tiles := by
    let N := univ.filter (fun k => ({l,i,k} : Finset Label) ∈ A.tiles)
    have sub : N ⊆ (A.neighbors l).erase i := by
      intro k hk
      have t := (mem_filter.mp hk).2
      exact mem_erase.mpr ⟨(tile_ne A t).2.2.symm,(on_edge' t).member⟩
    have e : N = (A.neighbors l).erase i := eq_of_subset_of_card_le sub (by
      have d : N.card = 2 := A.two_tiles hy (by norm_num) cap l i ((A.neighbor_iff ..).mp ei)
      rw [card_erase_of_mem ei, deg, d])
    have : j ∈ N := by rw [e]; exact mem_erase.mpr ⟨ij.symm,ej⟩
    exact (mem_filter.mp this).2
  obtain ⟨i,j,k,ij,ik,jk,eq⟩ := card_eq_three.mp deg
  have ei : i ∈ A.neighbors l := by simp [eq]
  have ej : j ∈ A.neighbors l := by simp [eq]
  have ek : k ∈ A.neighbors l := by simp [eq]
  exact ⟨i,j,k,eq,pair i j ei ej ij,pair j k ej ek jk,pair k i ek ei ik.symm⟩

set_option maxHeartbeats 1300000 in
theorem star_inside (hy : admissible Y) (cap : Cap Y 0.845) {l i j k : Label}
    (t1 : {l,i,j} ∈ A.tiles) (t2 : {l,j,k} ∈ A.tiles) (t3 : {l,k,i} ∈ A.tiles) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ Y l = x • Y i + y • Y j + z • Y k := by
  obtain ⟨li,lj,ij⟩ := tile_ne A t1
  obtain ⟨_,lk,jk⟩ := tile_ne A t2
  have ki := (tile_ne A t3).2.2
  have t1' : {l,j,i} ∈ A.tiles := by rwa [show ({l,j,i} : Finset Label) = {l,i,j} from congrArg (insert l) (Finset.pair_comm j i)]
  have t3' : {l,i,k} ∈ A.tiles := by rwa [show ({l,i,k} : Finset Label) = {l,k,i} from congrArg (insert l) (Finset.pair_comm i k)]
  have nz := A.side_nonzero hy (by norm_num) cap t1 li lj ij
  have s := A.opposite_sides hy (by norm_num) cap t1 t3' li lj ij lk ki.symm jk
  have t := A.opposite_sides hy (by norm_num) cap t1' t2 lj li ij.symm lk jk ki.symm
  have sw (a b c : V) : sideMap a c b = -sideMap a b c := by
    change PhysicalFace.oriented _ _ _ = -PhysicalFace.oriented _ _ _
    unfold PhysicalFace.oriented
    ring
  rw [sw _ (Y i), sw _ (Y k), neg_mul_neg] at t
  let d := sideMap (Y k) (Y i) (Y j) / sideMap (Y l) (Y i) (Y j)
  let a := -(sideMap (Y l) (Y k) (Y j) / sideMap (Y l) (Y i) (Y j))
  let b := -(sideMap (Y l) (Y i) (Y k) / sideMap (Y l) (Y i) (Y j))
  have neg {u v : ℝ} (h : u*v < 0) : 0 < -(v/u) := by
    rcases mul_neg_iff.mp h with h | h
    · exact neg_pos.mpr (div_neg_of_neg_of_pos h.2 h.1)
    · exact neg_pos.mpr (div_neg_of_pos_of_neg h.2 h.1)
  have ap : 0 < a := neg t
  have bp : 0 < b := neg s
  have eq : d • Y l = a • Y i + b • Y j + Y k := by
    have ek : Y k = d • Y l + (-a) • Y i + (-b) • Y j := by
      simpa only [a,b,neg_neg] using basis_expand (Y l) (Y i) (Y j) (Y k) nz
    rw [ek, neg_smul a, neg_smul b]; abel
  have pos (j : Label) (edge : A.Edge l j) : 0 < ⟪Y l,Y j⟫ := by
    obtain ⟨_,t,h,hl,hj⟩ := (A.edge ..).mp edge
    obtain ⟨n,s,hn,hs,on,_⟩ := A.tile_plane cap h
    have := edge_product_of_support hn (hy.2 l) (hy.2 j) (h := 0.845)
      (by norm_num) (hs.trans_eq (on l hl).symm) (hs.trans_eq (on j hj).symm)
    norm_num at this; linarith
  have dp : 0 < d := by
    have g := congrArg (fun v => ⟪Y l, v⟫) eq
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hy.2 l,one_pow,mul_one] at g
    rw [g]
    exact add_pos (add_pos (mul_pos ap (pos i (on_edge t1))) (mul_pos bp (pos j (on_edge t2)))) (pos k (on_edge t3))
  refine ⟨d⁻¹*a,d⁻¹*b,d⁻¹,by positivity,by positivity,by positivity,?_⟩
  have g := congrArg (d⁻¹ • ·) eq
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ dp.ne',one_smul] using g
end T31.Fan

-- The local theorem audit includes private lemmas.
