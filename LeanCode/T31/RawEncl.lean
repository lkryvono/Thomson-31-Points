module
public import T31.RawIV

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
variable {v b p q e a w k n i j l h : ℕ} {x y t s : ℝ} {f : Row}
theorem Encl.uprod (u : Encl f k x) (w : ℕ) :
    IsCost (pmul f k w U) (diff w U) (rdS w*x) := by
  simpa only [measuredP,← sub_div,rdS] using u.prod w U

theorem Encl.fee (u : Encl f k x) (w : ℕ) :
    AtFee (unbiased 1 (diff w U) (pmul f k w U)) 1 (rdS w*x) := (u.uprod w).done

theorem Encl.negative (u : Encl f k x) (w : ℕ) (hw : w < 2^56) :
    AtFee (unbiased 1 (diff w U) (pmul f k (2*U-w) U)) 1 (-rdS w*x) := by
  have E : w ≤ 2*U := by unfold U;omega
  have e : diff (2*U-w) U = diff w U := by
    change 2*U-w-U+(U-(2*U-w)) = w-U+(U-w)
    omega
  have g : rdS (2*U-w) = -rdS w := rd_neg (Nat.sub_add_cancel E)
  rw [← g,← e]
  exact u.fee _

theorem Parts.off (P : Parts f k x) (R : Encl f 1 y) (a : rdS l ≤ t) (b : t ≤ rdS h)
    (w : ℕ) (hw : w < 2^56) :
    AtFee (offG 1 f k l h w) 2 (t*x - rdS w*y) := by
  rw [sub_eq_add_neg,← neg_mul];exact (P.iv a b).add (R.negative w hw)

theorem at_two {x y z : ℝ} {l h : ℕ}
    (a : AtFee l i x) (b : AtFee h i y) (e : z ≤ x ∨ z ≤ y) :
    AtFee (max l h) i z :=
  (a.max b).mono (e.elim (fun t => t.trans (le_max_left ..)) (fun t => t.trans (le_max_right ..)))

theorem linear {y l h : ℝ} (p : l≤y) (q : y≤h) (x : ℝ) :
    y*x ≤ l*x ∨ y*x ≤ h*x := by
  rcases le_total x 0 with e|e
  · exact Or.inl (mul_le_mul_of_nonpos_right p e)
  exact Or.inr (mul_le_mul_of_nonneg_right q e)

end
end T31.One.Lane.Fix
