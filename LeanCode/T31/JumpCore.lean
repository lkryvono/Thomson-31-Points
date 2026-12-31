module
public import Mathlib.Analysis.Convex.Deriv
public import Lean

@[expose] public section

/-! Convexity on consecutive spans, with no derivative assumptions at
0 or 1. Joining two spans uses only the ordered one-sided derivatives. -/
namespace T31.Jump
open Set
noncomputable section
set_option maxHeartbeats 600000

def Joined (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ l r, HasDerivWithinAt f l (Iio x) x ∧ HasDerivWithinAt f r (Ioi x) x ∧ l ≤ r

def Ends (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ d, HasDerivWithinAt f d (Ioi a) a → d ≤ slope f a b) ∧
  (∀ d, HasDerivWithinAt f d (Iio b) b → slope f a b ≤ d)

theorem chord {f : ℝ → ℝ} {a x b : ℝ} (ax : a < x) (xb : x < b)
    (h : slope f a x ≤ slope f x b) : slope f a x ≤ slope f a b ∧ slope f a b ≤ slope f x b := by
  simp only [slope_def_field] at *
  have p := sub_pos.mpr ax
  have q := sub_pos.mpr xb
  have r := sub_pos.mpr (ax.trans xb)
  rw [div_le_div_iff₀ p q] at h
  rw [div_le_div_iff₀ p r,div_le_div_iff₀ r q]
  constructor <;> linarith only [h]

theorem joint {f : ℝ → ℝ} {a x b : ℝ} (ax : a < x) (xb : x < b)
    (l : Ends f a x) (r : Ends f x b) (mid : Joined f x) : Ends f a b := by
  obtain ⟨p,q,u,v,h⟩ := mid
  have e := chord ax xb ((l.2 _ u).trans (h.trans (r.1 _ v)))
  exact ⟨fun d z => (l.1 _ z).trans e.1,fun d z => e.2.trans (r.2 _ z)⟩

def Spans (s : Finset ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ a b, 0 ≤ a → b ≤ 1 → a < b → (∀ z ∈ s, z ∉ Ioo a b) → ConvexOn ℝ (Icc a b) f

theorem ends {s : Finset ℝ} {f : ℝ → ℝ}
    (ordered : ∀ x ∈ Ioo (0:ℝ) 1, Joined f x)
    (a b : ℝ) (lo : 0 ≤ a) (hi : b ≤ 1) (lt : a < b)
    (pieces : ∀ u v, a ≤ u → v ≤ b → u < v → (∀ z ∈ s, z ∉ Ioo u v) →
      ConvexOn ℝ (Icc u v) f) : Ends f a b := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    have c := pieces a b le_rfl le_rfl lt (by simp)
    exact ⟨fun d => c.le_slope_of_hasDerivWithinAt_Ioi ⟨le_rfl,lt.le⟩ ⟨lt.le,le_rfl⟩ lt,
      fun d => c.slope_le_of_hasDerivWithinAt_Iio ⟨le_rfl,lt.le⟩ ⟨lt.le,le_rfl⟩ lt⟩
  | @insert x s hx ih =>
    have step {u v : ℝ} (au : a ≤ u) (vb : v ≤ b) (uv : u < v) (off : x ∉ Ioo u v) :
        Ends f u v := by
      apply ih u v (lo.trans au) (vb.trans hi) uv
      intro c d uc dv cd clear
      refine pieces c d (au.trans uc) (dv.trans vb) cd ?_
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | m
      · exact fun h => off ⟨uc.trans_lt h.1,h.2.trans_le dv⟩
      · exact clear _ m
    by_cases h : x ∈ Ioo a b
    · exact joint h.1 h.2 (step le_rfl h.2.le h.1 (by simp))
        (step h.1.le le_rfl h.2 (by simp)) (ordered x ⟨lo.trans_lt h.1,h.2.trans_le hi⟩)
    · exact step le_rfl le_rfl lt h

theorem global {s : Finset ℝ} {f : ℝ → ℝ} (pieces : Spans s f)
    (ordered : ∀ x ∈ Ioo (0:ℝ) 1, Joined f x) : ConvexOn ℝ (Icc 0 1) f := by
  apply convexOn_of_slope_mono_adjacent (convex_Icc 0 1)
  intro x y z hx hz xy yz
  have a : 0 < y := hx.1.trans_lt xy
  have b : y < 1 := yz.trans_le hz.2
  obtain ⟨l,r,dl,dr,lr⟩ := ordered y ⟨a,b⟩
  have u := ends (s := s) ordered x y hx.1 b.le xy
      (fun p q xp qy => pieces p q (hx.1.trans xp) (qy.trans b.le))
  have v := ends (s := s) ordered y z a.le hz.2 yz
      (fun p q yp qz => pieces p q (a.le.trans yp) (qz.trans hz.2))
  simpa only [slope_def_field] using (u.2 _ dl).trans (lr.trans (v.1 _ dr))
end
end T31.Jump

-- The local theorem audit includes private lemmas.
