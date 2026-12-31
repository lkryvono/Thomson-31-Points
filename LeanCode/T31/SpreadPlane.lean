module
public import T31.LeastSpread

@[expose] public section

/-! Convert the extremal triple of radial directions back to chords. -/
namespace T31.Two
open scoped RealInnerProductSpace

def Spread (Y : Config) (a : Fin 3 → Label) (H : ℝ) : Prop :=
  ∀ X : Fin 3 → ℝ, (∀ j, X j = (⟪Y (a j), Y (a (j+1))⟫ - H^2) / (1 - H^2)) →
    1 + X 0 + X 1 + X 2 ≤ 0

set_option maxHeartbeats 900000 in
theorem spread_plane {Y : Config} (hy : admissible Y) {h h' : ℝ}
    (h0 : 0 ≤ h') (h1 : h < 1) (lo : Cap Y h') (no : ¬ Cap Y h) :
    ∃ (n : V) (H : ℝ), ‖n‖ = 1 ∧ h' < H ∧ H ≤ h ∧ (∀ l, ⟪n,Y l⟫ ≤ H) ∧
      ∃ a : Fin 3 → Label, Function.Injective a ∧ (∀ j, ⟪n,Y (a j)⟫ = H) ∧ Spread Y a H := by
  obtain ⟨n,H,hn,hl,hh,top,S,sz,onS,rich⟩ := least_rich h0 lo no
  have pos : 0 < 1-H^2 := by nlinarith
  let s := √(1-H^2)
  have ss : s^2 = 1-H^2 := Real.sq_sqrt pos.le
  have sp : 0 < s := Real.sqrt_pos.mpr pos
  let e (i : Label) := s⁻¹ • (Y i - H • n)
  have ortho : ∀ i ∈ S, Ortho n (e i) := by
    intro i hi
    have ne : ⟪n,Y i - H • n⟫ = 0 := by
      rw [inner_sub_right,real_inner_smul_right,onS i hi,real_inner_self_eq_norm_sq,hn]; ring
    have ns : ‖Y i - H • n‖ ^ 2 = s^2 := by
      rw [norm_sub_sq_real,hy.2,real_inner_smul_right,real_inner_comm,onS i hi,norm_smul,
        hn,mul_one,Real.norm_eq_abs,sq_abs,ss]
      ring
    refine ⟨hn, ?_, by dsimp [e]; rw [real_inner_smul_right,ne,mul_zero]⟩
    dsimp [e]
    rw [norm_smul,norm_inv,Real.norm_of_nonneg sp.le,
      (pow_left_inj₀ (norm_nonneg _) sp.le two_ne_zero).mp ns,inv_mul_cancel₀ sp.ne']
  have opp : ∀ v : V, ⟪n,v⟫ = 0 → v ≠ 0 → ∃ i ∈ S, ⟪v,e i⟫ < 0 := by
    intro v nv vn
    have vp := norm_pos_iff.mpr vn
    have vr : Ortho n (‖v‖⁻¹ • (-v)) := by
      refine ⟨hn,?_,?_⟩
      · rw [norm_smul,norm_inv,Real.norm_of_nonneg vp.le,norm_neg,inv_mul_cancel₀ vp.ne']
      · rw [real_inner_smul_right,inner_neg_right,nv,neg_zero,mul_zero]
    obtain ⟨i,hi,k⟩ := rich _ vr
    rw [real_inner_smul_left,inner_neg_left] at k
    have vi : ⟪v,Y i⟫ < 0 := neg_pos.mp (pos_of_mul_pos_right k (inv_nonneg.mpr vp.le))
    refine ⟨i,hi,?_⟩
    dsimp [e]
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      show ⟪v,n⟫ = 0 from (real_inner_comm _ _).trans nv,mul_zero,sub_zero]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr sp) vi
  obtain ⟨a,inj,mem,spr⟩ := spread_triple sz e ortho opp
  refine ⟨n,H,hn,hl,hh,top,a,inj,fun j => onS _ (mem j),?_⟩
  intro X hx
  have value : ∀ j, X j = ⟪e (a j),e (a (j+1))⟫ := by
    intro j
    rw [hx,← ss]
    dsimp only [e]
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, real_inner_smul_right, real_inner_comm n (Y (a j)),
      onS _ (mem j), real_inner_smul_left, inner_sub_right, onS _ (mem _),
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    field_simp
    ring
  rw [value 0,value 1,value 2]
  exact spr
end T31.Two

-- The local theorem audit includes private lemmas.
