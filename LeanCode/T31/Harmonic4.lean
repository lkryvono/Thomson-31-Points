module
public import T31.Balance4
public import T31.FixBase

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Fix
def channel104 (g i : ℕ) := ((fieldP (biased104 g) i:ℝ)-L)/scale

theorem scalar_m {d : Data} {dr : ℕ} (ht : topology d = true) (b : dr<174) (l : ℕ) :
   chargeM d l (ends d (dr/2)).1 (ends d (dr/2)).2 = scalarM d dr l := by
  obtain ⟨x,y⟩ := ends_eq ht (show dr/2 < 87 by omega)
  rw [chargeM,x,y]
  rfl

theorem digit_signed (g i : ℕ) :
    (fieldP (biased104 g) i:ℝ)-L = (pos104 g (23-i):ℝ)-neg104 g (23-i) := by
  change (dig104 g (23-i):ℝ)-L = _
  unfold pos104 neg104
  rcases le_total L (dig104 g (23-i)) with u|u
  · rw [Nat.cast_sub u,Nat.sub_eq_zero_of_le u,Nat.cast_zero,sub_zero]
  rw [Nat.cast_sub u,Nat.sub_eq_zero_of_le u,Nat.cast_zero]
  ring

theorem sum104 {g : ℕ} (a : Balanced g) (d : Data) (dr : ℕ) :
    (product104 d dr g:ℝ)-L =
     ∑ i : T24, (scalarM d dr i:ℝ) * ((fieldP (biased104 g) i:ℝ)-L) := by
  have t := congrArg (Nat.cast (R:=ℝ)) (a.mul d dr)
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul] at t
  simp only [digit_signed,mul_sub,sum_sub_distrib]
  linarith only [t]

theorem ceil104 (x : ℕ) :
    (x:ℝ)-L ≤ ((↑((big*unit+x+99999999999-L)/unit:ℕ):ℝ) - big)*scale := by
  have p : L≤big*unit := by decide +kernel
  have u := le_ceil (big*unit+x-L) unit (by decide)
  rw [show big*unit+x-L+(unit-1) = big*unit+x+99999999999-L from by
    have e : unit-1 = 99999999999 := rfl
    omega,Nat.cast_sub (p.trans (Nat.le_add_right ..)),Nat.cast_add,Nat.cast_mul,unit_cast] at u
  linarith only [u]

theorem harmonic_upper {d : Data} {g dr : ℕ} (ht : topology d = true) (b : dr<174)
    (a : Balanced g) (F : ℕ → ℝ) (u : ∀ i, i<24 → F i ≤ channel104 g i) :
    (∑ i : T24, ((chargeM d i (ends d (dr/2)).1 (ends d (dr/2)).2:ℝ)/scale) * F i) ≤
     val (harmonic (coeff d dr) g) := by
  simp only [scalar_m ht b]
  apply le_trans (b:=(∑ i : T24, ((scalarM d dr i:ℝ)/scale) * channel104 g i))
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (u _ i.isLt) (div_nonneg (Nat.cast_nonneg _) scale_pos.le)
  rw [Fix.val,le_div_iff₀ scale_pos]
  apply le_of_mul_le_mul_right _ scale_pos
  apply le_trans _ (ceil104 (product104 d dr g))
  rw [sum104 a,sum_mul,sum_mul]
  apply sum_le_sum
  intro i _
  unfold channel104
  exact le_of_eq (by field_simp [scale_pos.ne'])

end
end T31.One.Lane
