module
public import T31.QuadBands
public import T31.Geometry31

@[expose] public section
noncomputable section
namespace T31.Quad
open Two Finset Face CaseGeometry
open scoped RealInnerProductSpace
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def cn : ℤ := 865077746561
def h0 : List ℤ := cn::qp.H.tail
def nonCuts : List ℤ := [9963750, 10680625, 10859843, 10949452, 11039062, 11397500, 12831250, 13548125, 14265000, 14981875, 15698750, 17132500, 17849375, 18566250, 19283125, 19641562, 20000000]
theorem non_check :
    posOn (2^1024) (2^1023) 37 (residO (pk (2^1024)) scale h0) 10000000 8530000 nonCuts = true := by decide +kernel
theorem non {r : ℝ} (a : 0.853 < r) (b : r ≤ 2) : rd cn ≤ 2 * qp.R r := by
  have endc : last 8530000 nonCuts = 20000000 := by decide
  have p := resid_sound (show (2:ℤ)^1024 = 2*2^1023 by rw [pow_succ,mul_comm]) (by decide : 0 < scale)
    (by decide : h0.length ≤ 22) (by decide : (0:ℤ) < 10000000) non_check (r:=r)
    (by linarith) (by push_cast;linarith) (by rw [endc];push_cast;linarith)
  have e (x : ℝ) : serD 0 h0 x = cn + serD 0 qp.H x := by
    change serD 0 (cn::qp.H.tail) x = cn + serD 0 (0::qp.H.tail) x
    simp only [serD,List.length_cons,sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,
      show Zonal.D 0 0 x = 1 from P_zero x]
    push_cast;ring
  rw [e,add_div] at p
  unfold rd Params.R
  linarith

def base : ℝ := 378 * rd cn - 31/2 * rd (sumI qp.H)
theorem series_bound {Y : Config} (hy : admissible Y) :
    -(31/2 * rd (sumI qp.H)) + ∑ e ∈ Pairs, 2 * qp.R (chord Y e.1 e.2) ≤ energy Y := by
  let f := coefs scale qp.H
  have g : ∀ l, 1 ≤ l → l ≤ 16 → 0 ≤ f l := by
    intro l hl hu
    apply div_nonneg _ spos.le
    have h : (0:ℤ) ≤ qp.H.getD l 0 := (by decide : ∀ j : Fin 17, 0 ≤ qp.H.getD j.val 0) ⟨l,by omega⟩
    exact_mod_cast h
  have a := series_pairs hy.2 16 f g
  have z : f 0 = 0 := by norm_num [f,coefs,qp]
  have e : rd (sumI qp.H) = ∑ i ∈ Icc 1 16, f i := by
    have r : range qp.H.length = insert 0 (Icc 1 16) := by
      change range 17 = _;ext x;simp only [mem_range,mem_insert,mem_Icc];omega
    rw [rd,sumI_eq,sum_div,r]
    change ∑ i ∈ insert 0 (Icc 1 16), f i = _
    rw [sum_insert (by simp),z,zero_add]
  rw [e]
  rw [z,mul_zero,zero_sub] at a
  refine (add_le_add a le_rfl).trans_eq ?_
  have eq : ∑ e ∈ Pairs, 2 * qp.R (chord Y e.1 e.2) =
      T31.pairs (fun i j => 2 * qp.R (chord Y i j)) := by
    simp only [Pairs,Faceted.pairs,sum_filter,Fintype.sum_prod_type,T31.pairs]
  rw [eq,← pairs_add,energy_eq_pairs]
  apply congrArg T31.pairs
  funext i j
  change hs 16 (coefs scale qp.H) ⟪Y i,Y j⟫ + 2 * qp.R (chord Y i j) = _
  rw [hs_serD _ _ _ (by decide),inner_eq_chord hy.2,Params.R,chord];ring

theorem residual {Y : Config} {A : Faceted Y} (g : Geometry A) :
    base + ∑ e ∈ A.edges, 2 * qp.R (chord Y e.1 e.2) ≤ energy Y := by
  have out := (A.counts g.admiss (by norm_num) g.cap g.facial).2.2.2.1
  have h := series_bound g.admiss
  rw [← sum_sdiff (show A.edges ⊆ Pairs from filter_subset _ _)] at h
  have m : ∑ _ ∈ Pairs \ A.edges, rd cn ≤
      ∑ e ∈ Pairs \ A.edges, 2 * qp.R (chord Y e.1 e.2) := by
    apply sum_le_sum
    intro e he
    obtain ⟨ij,hn⟩ := (nonedge_mem A e).mp he
    exact non (lt_of_not_ge (fun h => hn (g.contact _ _ ij.ne h))) (chord_le g.admiss.2 _ _)
  rw [sum_const,out,nsmul_eq_mul] at m
  push_cast at m
  unfold base
  linarith
end T31.Quad

-- The local theorem audit includes private lemmas.
