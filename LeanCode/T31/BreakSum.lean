module
public import T31.Breaks4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block Finset
set_option maxRecDepth 8192
variable {d : Data} {ep : EP} {f : Row} {m i k j l h : ℕ} {s L H x y u v : ℝ}
def partPay (f : Row) (ep : EP) (i len j : ℕ) :=
  jumpN f (41+12*j) (atN ep.js 336 (i*len+j+1))
def tax (L H r : ℝ) := scale*(r-L)*(H-r)/(H-L)
def BreakCost (d : Data) (m : ℕ) (u v L H : ℝ) (f : Row) (ep : EP) (i : ℕ) :=
  ∀ j ∈ interior d L H, tax L H (knot d (j+1))*deltaF d m u v j ≤
    jumpR (partPay f ep i (d.k-1) j)

theorem tax_id (lh : L<H) (r y : ℝ) :
    scale*(H-L)*y*phase L H r*(1-phase L H r) = tax L H r*y := by
  unfold phase tax
  field_simp [(sub_pos.mpr lh).ne']
  ring

theorem BreakCost.sum (p : BreakCost d m u v L H f ep i)
    (w : knots d = true) (lh : L<H) :
    (∑ x ∈ times d L H, scale*(H-L)*penaltyJ d m u v L H x*x*(1-x)) ≤
      jumpR (jumpsN f ep i (d.k-1)) := by
  classical
  rw [times,sum_image (sepE w lh)]
  calc
    _ ≤ ∑ j ∈ interior d L H, jumpR (partPay f ep i (d.k-1) j) := by
      apply sum_le_sum
      intro j hj
      rw [at_break w lh hj,ph,tax_id lh]
      exact p j hj
    _ ≤ ∑ j ∈ range (d.k-1-1), jumpR (partPay f ep i (d.k-1) j) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _;exact div_nonneg (Nat.cast_nonneg _) (by positivity)
    _ = _ := by simp only [jumpR,jumpsN,partPay,Nat.cast_sum,Finset.sum_div]

end
end T31.One.Lane.Fix
