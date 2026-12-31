module
public import T31.Geometry31
public import T31.HullOrientedSides
public import T31.HullEnergy
public import T31.CellLower
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- Two vector supports, applied in the same frame. -/
theorem common_frame {x y a b : V} {c p m t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hc : c ≤ t - (p-m)*‖x-y‖^2) :
    c + p*(2*⟪a,x-y⟫ - ‖a‖^2) - m*(4-2*⟪b,x+y⟫ + ‖b‖^2) ≤ t := by
  have ha := sq_nonneg ‖a - (x-y)‖
  have hb := sq_nonneg ‖b - (x+y)‖
  rw [norm_sub_sq_real] at ha hb
  have h : ‖x-y‖^2 + ‖x+y‖^2 = 4 := by
    rw [norm_sub_sq_real,norm_add_sq_real,hx,hy]
    ring
  have hh : ‖x-y‖^2 ≤ 4-2*⟪b,x+y⟫ + ‖b‖^2 := by linarith only [h,hb]
  have hl : 2*⟪a,x-y⟫ - ‖a‖^2 ≤ ‖x-y‖^2 := by linarith only [ha]
  linarith only [hc, mul_le_mul_of_nonneg_left hl hp, mul_le_mul_of_nonneg_left hh hm]

theorem interpolate {a b p q m n d t u : ℝ}
    (l : a ≤ t - (p-m)*d) (r : b ≤ t - (q-n)*d) (hu : 0 ≤ u) (hv : u ≤ 1) :
    (1-u)*a + u*b ≤ t - ((1-u)*p + u*q - ((1-u)*m + u*n))*d := by
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hv), mul_le_mul_of_nonneg_left r hu]

def half (z a b : V) (c p m s : ℝ) :=
  c/2 + p*(2*s*⟪a,z⟫ - ‖a‖^2/2) - m*(2-2*⟪b,z⟫ + ‖b‖^2/2)

theorem split_frame {x y a b : V} {c p m t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hc : c ≤ t - (p-m)*‖x-y‖^2) :
    half x a b c p m 1 + half y a b c p m (-1) ≤ t := by
  have g := common_frame (a:=a) (b:=b) hx hy hp hm hc
  rw [inner_sub_right,inner_add_right] at g
  unfold half
  linarith only [g]

theorem opposite_pair {Y : Config} (k l : Label) (hy : admissible Y) (F : V ≃ₗᵢ[ℝ] V)
    (a b : V) {c p m t : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m)
    (hc : c ≤ t - (p-m)*‖Y k-Y l‖^2) :
    half (F (Y k)) a b c p m 1 + half (F (Y l)) a b c p m (-1) ≤ t := by
  exact split_frame (by rw [F.norm_map,hy.2]) (by rw [F.norm_map,hy.2]) hp hm
    (by rw [← F.map_sub,F.norm_map]; exact hc)

theorem assigned_inj {E N : Type} {S : Finset E} {q : E → N} {role : N → ℕ}
    {index : E → ℕ} (ix : Function.Injective index)
    (used : ∀ e ∈ S, role (q e) = 128 + index e) :
    Set.InjOn q (S : Set E) := by
  intro x hx y hy eq
  have h := used x hx
  rw [eq,used y hy] at h
  exact ix (Nat.add_left_cancel h.symm)

/-- Exactly one independent or coupled payment for each unordered nonedge. -/
theorem assign {E N : Type} [DecidableEq N] {S : Finset E} {P : Finset N} {q : E → N}
    (sub : ∀ e ∈ S, q e ∈ P) (inj : Set.InjOn q (S : Set E))
    {free ψ : N → ℝ} {a b : E → ℝ}
    (idle : ∀ n ∈ P \ S.image q, free n ≤ ψ n)
    (pair : ∀ e ∈ S, a e + b e ≤ ψ (q e)) :
    ∑ n ∈ P \ S.image q, free n + ∑ e ∈ S, (a e + b e) ≤ ∑ n ∈ P, ψ n := by
  have s : S.image q ⊆ P := by
    intro n h
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact sub e he
  rw [← sum_sdiff s, sum_image inj]
  exact add_le_add (sum_le_sum idle) (sum_le_sum pair)

end
end T31.One
