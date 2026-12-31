module
public import T31.DeckQ

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def qRef (r u v : ℝ) :=
  -(1+Jet.dot.v r-Jet.dot.v u-Jet.dot.v v)*(Jet.dot.v r-Jet.dot.v u*Jet.dot.v v)
def roundedM (a b c : SideBox) := measuredP (qM a b c-big)
variable {r u v : ℝ} {a b c : SideBox} {D g : I}
theorem FieldBox.correction (p : FieldBox a b c g D r u v) : qRef r u v ≤ roundedM a b c := by
  have B := (((one.add p.x.dot).sub p.y.dot).sub p.z.dot)
  have f := (B.mul (cof_box p.x p.y p.z)).neg.hi
  have e := (((one.sub p.y.dot).mul (one.sub p.z.dot)).sq.half.half).hi
  have l : qRef r u v ≤ val (qM a b c) := by
    unfold qM
    dsimp only
    rw [min_val,val_mono.map_min]
    apply le_min
    · unfold qRef; rw [neg_mul];exact f
    · have h := sum_cap (Jet.dot.v r) (Jet.dot.v u) (Jet.dot.v v)
      apply le_trans h
      rw [show ∀ x : ℝ, x/4 = x/2/2 from fun x => by ring]
      exact e
  exact l.trans (div_le_div_of_nonneg_right (sub_up ..) scale_pos.le)

theorem roundedM_ok (x : qM a b c-big≤10^18) :
    E (cst (qM a b c-big)) (roundedM a b c) (10^7) := by
  refine E.iv _ _ le_rfl le_rfl ?_
  unfold roundedM measuredP
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) scale_pos.le),div_le_iff₀ scale_pos]
  exact (Nat.cast_le (α:=ℝ) |>.mpr x).trans_eq (by norm_num [scale])

theorem FieldBox.qCapI (p : FieldBox a b c g D r u v) (w : Invs a b c r u v)
    (x : qM a b c-big≤10^18) :
    qSum r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v) ≤ val (qCap a b c g).h := by
  have L := one.sub ((((p.y.dot.add p.z.dot).mul ((one.add p.x.dot).add p.x.sq)).mul w.dot).mul w.dot)
  have K := (((p.x.sq.mul (roundedM_ok x)).mul w.dot).mul p.gi)
  apply le_trans _ (L.add K).hi
  have pos := inv_nonneg.mpr (show 0≤1+Jet.dot.v r from add_nonneg zero_le_one (pos_dot _ p.r0))
  have b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.correction (sq_nonneg r)) pos)
    (inv_nonneg.mpr p.tri.det.le)
  unfold qSum
  dsimp only
  unfold qRef at b
  simp only [div_eq_mul_inv,mul_inv,← inv_pow] at *
  linarith only [b]
theorem FieldBox.qSumI (p : FieldBox a b c g D r u v) (w : Invs a b c r u v)
    (x : qM a b c-big≤10^18) :
    qSum r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v) ≤ val (qS a b c g) := by
  rw [qS,min_val,val_mono.map_min]
  refine le_min ?_ (p.qCapI w x)
  have H := p.swap.qOtherI w.beta
  rw [show Lane.gram r v u = Lane.gram r u v by unfold Lane.gram Δ;ring] at H
  rw [← qSum_id p.tri.start p.tri.stop _ _ _ p.tri.det]
  exact ((p.qOwnI.add (p.qOtherI w.beta)).add H).hi

end
end T31.One.Lane.Fix
