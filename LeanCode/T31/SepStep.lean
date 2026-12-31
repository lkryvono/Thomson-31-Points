module
public import T31.TwoPairScal

@[expose] public section

/-! Raise the strict lower bound on every chord. The polynomial may change
between steps, and its residual is tested only on the already known range. -/
namespace T31.Two
open scoped RealInnerProductSpace
def Beyond (Y : Config) (lo : ℤ) := ∀ i j, i ≠ j → (lo : ℝ) < 1000 * ‖Y i - Y j‖

set_option maxHeartbeats 1500000 in
theorem sepStep {Y : Config} (hY : minimizes Y) (hu : energy Y ≤ U)
    {lo hi : ℤ} (hlo : Beyond Y lo)
    {X H W Z : ℤ} {D : PairData} {G : Grid} {cs cuts : List ℤ}
    (hres : posOn W Z 37 (residO (pk W) D.S (D.p0 :: D.rows.map PairRow.p)) 1000 lo cs = true)
    (hsc : pairScal X H 28 D cuts = true)
    (hf : ∀ m < 5, pairFree G D m = true)
    (hparam : W = 2*Z ∧ last lo cs = 2000 ∧ G.d = 100000 ∧ G.e = 200001 ∧
      (G.a1 : ℤ) = 100*lo ∧ (G.a2 : ℤ) = 100*lo ∧ D.Dt = 2000000 ∧
      D.a = 2000000 - hi^2 ∧ D.b = 2000000 - lo^2 ∧ 0 ≤ lo ∧ hi < 1000) :
    Beyond Y hi := by
  obtain ⟨hw,hl,gd,ge,g1,g2,dt,da,db,l0,u1⟩ := hparam
  obtain ⟨hS,_,_,_,_,_,hD,_⟩ := pairScal_sound hsc
  have hp : ∀ i j, i ≠ j → hs 17 (pv D) ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
    intro i j ij
    have len : (D.p0 :: D.rows.map PairRow.p).length = 17 + 1 := by simp [hD]
    rw [pv, hs_serD _ _ 17 len, inner_eq_chord hY.1.2]
    refine (resid_sound hw hS (by omega) (by norm_num) hres (chord_pos hY.1 ij) ?_ ?_).le
    · push_cast; exact (hlo _ _ ij).le
    · rw [hl]; push_cast; linarith [chord_le hY.1.2 i j]
  intro i j ij
  by_contra! h
  have lo0 : (0 : ℝ) ≤ lo := by exact_mod_cast l0
  have hi1 : (hi : ℝ) < 1000 := by exact_mod_cast u1
  have u := hlo _ _ ij
  have eq := inner_eq_chord hY.1.2 i j
  apply (not_lt.mpr hu)
  refine pair_excluded hsc hf (by rw [gd,ge]; decide) hY hp ij ?_ ?_ ?_ ?_
  · nlinarith [norm_nonneg (Y i - Y j)]
  · rw [da,dt]; push_cast
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 1000 * ‖Y i - Y j‖) h 2]
  · rw [db,dt]; push_cast
    nlinarith [pow_le_pow_left₀ lo0 u.le 2]
  · intro z zi zj
    have a1 : (G.a1 : ℝ) = 100 * lo := by exact_mod_cast g1
    have a2 : (G.a2 : ℝ) = 100 * lo := by exact_mod_cast g2
    left
    rw [a1,a2,gd]; push_cast
    constructor
    · linarith [hlo i z zi.symm]
    · linarith [hlo j z zj.symm]
end T31.Two

-- The local theorem audit includes private lemmas.
