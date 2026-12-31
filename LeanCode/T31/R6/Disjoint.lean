module
public import T31.R6.Gain

@[expose] public section

/-! Raise the constant Legendre coefficient by e/S. Pay for this exactly once
using 406 e/S of residual from a second disjoint short chord. -/
noncomputable section
namespace T31.Two
open Finset Zonal
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000

def credit (k l : Label) (δ : ℝ) (a b : Label) :=
  ((if a=k then if b=l then 406*δ else 0 else 0) +
   (if a=l then if b=k then 406*δ else 0 else 0)) - δ

theorem total_credit {s : Finset Label} (hn : s.card = 29) {k l : Label} (hk : k ∈ s)
    (hl : l ∈ s) (ne : k ≠ l) (δ : ℝ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s.erase a, credit k l δ a b := by
  have h (i j : Label) (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j) :
      ∑ a ∈ s, ∑ b ∈ s.erase a, (if a=i then if b=j then 406*δ else 0 else 0) = 406*δ := by
    simp only [← ite_sum_zero, sum_ite_eq',hi, if_true]
    simp [ij.symm,hj]
  have z : ∑ a ∈ s, ∑ _ ∈ s.erase a, δ = 29*(28*δ) := by
    calc
      _ = ∑ _ ∈ s, 28*δ := sum_congr rfl fun a ha => by
        rw [sum_const,card_erase_of_mem ha,hn]; norm_num
      _ = _ := by rw [sum_const,hn]; norm_num
  simp only [credit,sum_sub_distrib,sum_add_distrib,h k l hk hl ne,h l k hl hk ne.symm,z]
  linarith

theorem adjusted {D : PairData} {X H w : ℤ} {cuts : List ℤ}
    (hX : X = 2*H) (hS : 0 < D.S) (hd : D.rows.length = 17)
    (hres : posOn X H 37 (residO (pk X) D.S ((D.p0+w)::D.rows.map PairRow.p)) 1000 519 cuts = true)
    {Y : Config} (hy : admissible Y) (sep : Separated Y) {a b : Label} (ne : a ≠ b)
    (u : 1000*‖Y a-Y b‖ ≤ last 519 cuts) :
    hs 17 (pv D) ⟪Y a,Y b⟫ + w / (D.S:ℝ) ≤ ‖Y a-Y b‖⁻¹ := by
  have z := sep a b ne
  unfold chord at z
  have len : (D.p0 :: D.rows.map PairRow.p).length = 17+1 := by simp [hd]
  rw [pv, hs_serD _ _ 17 len, inner_eq_chord hy.2, ← add_div]
  refine le_of_eq_of_le ?_ (resid_sound hX hS (by simp [hd]) (by norm_num) hres
    (chord_pos hy ne) (by push_cast; linarith) (by push_cast; exact u)).le
  congr 1
  have v : ∀ t, Zonal.D 0 0 t = 1 := fun t => P_zero t
  simp only [serD,List.length_cons,sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,v]
  push_cast
  ring

theorem disStep {Y : Config} (hY : minimizes Y) (hu : energy Y ≤ U) (sep : Separated Y)
    {lo hi e X H W Z : ℤ} {D : PairData} {G : Grid} {cs gs cuts : List ℤ}
    (hres : posOn W Z 37 (residO (pk W) D.S ((D.p0-e)::D.rows.map PairRow.p)) 1000 519 cs = true)
    (hgain : posOn W Z 37 (residO (pk W) D.S ((D.p0+405*e)::D.rows.map PairRow.p)) 1000 519 gs = true)
    (hsc : pairScal X H 28 D cuts = true)
    (hf : ∀ m < 5, pairFree G D m = true)
    (hparam : W = 2*Z ∧ last 519 cs = 2000 ∧ last 519 gs = 1055-lo ∧
      G.d = 100000 ∧ G.e = 200001 ∧ G.a1 = 51900 ∧ G.a2 = 51900 ∧ D.Dt = 2000000 ∧
      D.a = 2000000 - hi^2 ∧ D.b = 2000000 - lo^2 ∧ 0 ≤ lo ∧ hi < 1000)
    {i j k l : Label} (ij : i ≠ j) (kl : k ≠ l)
    (hk : k ∈ ({i,j} : Finset Label)ᶜ) (hl : l ∈ ({i,j} : Finset Label)ᶜ)
    (le : ‖Y i-Y j‖ + ‖Y k-Y l‖ ≤ 1.055)
    (hlo : (lo:ℝ) < 1000*‖Y i-Y j‖) : (hi:ℝ) < 1000*‖Y i-Y j‖ := by
  obtain ⟨hw,hlast,hbound,gd,ge,g1,g2,dt,da,db,l0,u1⟩ := hparam
  obtain ⟨hS,_,_,_,_,_,hD,_⟩ := pairScal_sound hsc
  have hp (a b : Label) (ne : a ≠ b) :
      hs 17 (pv D) ⟪Y a,Y b⟫ + credit k l (e/(D.S:ℝ)) a b ≤ ‖Y a-Y b‖⁻¹ := by
    have low := hres
    rw [sub_eq_add_neg] at low
    have z := adjusted hw hS hD low hY.1 sep ne (by rw [hlast]; push_cast; linarith [chord_le hY.1.2 a b])
    have spec (he : (a=k ∧ b=l) ∨ (a=l ∧ b=k)) :
        hs 17 (pv D) ⟪Y a,Y b⟫ + 405*(e/(D.S:ℝ)) ≤ ‖Y a-Y b‖⁻¹ := by
      have e1 : ‖Y a-Y b‖ = ‖Y k-Y l‖ := by
        rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact rfl; exact norm_sub_rev _ _
      have t := adjusted hw hS hD hgain hY.1 sep ne (by rw [hbound,e1]; push_cast; linarith)
      push_cast at t
      rw [mul_div_assoc] at t
      exact t
    rw [Int.cast_neg,neg_div] at z
    unfold credit
    split_ifs <;> first | solve | grind | linarith only [z] | linarith only [spec (by grind)]
  by_contra! h
  have lo0 : (0 : ℝ) ≤ lo := by exact_mod_cast l0
  have hi1 : (hi : ℝ) < 1000 := by exact_mod_cast u1
  have eq := inner_eq_chord hY.1.2 i j
  apply (not_lt.mpr hu)
  refine pair_gain hsc hf (by rw [gd,ge]; decide) hY _ (total_credit (others_card ij) hk hl kl _) hp ij ?_ ?_ ?_ ?_
  · nlinarith [norm_nonneg (Y i - Y j)]
  · rw [da,dt]; push_cast
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1000 * ‖Y i - Y j‖) h 2]
  · rw [db,dt]; push_cast
    nlinarith [pow_le_pow_left₀ lo0 hlo.le 2]
  · intro z zi zj
    left
    rw [g1,g2,gd]; push_cast
    have i1 := sep i z zi.symm
    have j1 := sep j z zj.symm
    unfold chord at *
    constructor <;> linarith
end T31.Two
