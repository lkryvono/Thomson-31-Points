module
public import T31.BankFast
public import T31.BankDefs
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000
theorem fast_up (m d n : ℕ) (x : ℤ) :
    Fast4.up4 m d n x = up4 m d n x := by
  apply Bool.eq_iff_iff.mpr
  rw [Fast4.up4,up4,Nat.ble_eq,decide_eq_true_eq]
  have e : x = (x.toNat:ℤ) - (-x).toNat := by omega
  rw [← Int.ofNat_le]
  simp only [show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,show ∀ x y, Nat.mul x y = x*y from fun _ _ => rfl]
  push_cast
  constructor <;> intro H <;> linarith only [H,congrArg (fun z : ℤ => z*m) e]
theorem fast_precise (m d n : ℕ) (x : ℤ) :
    Fast4.precise4 m d n x = precise4 m d n x := by
  rw [Fast4.precise4,precise4,fast_up]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Nat.ble_eq,decide_eq_true_eq]
  have e : x = (x.toNat:ℤ) - (-x).toNat := by omega
  rw [← Int.ofNat_le]
  simp only [show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl,show ∀ x y, Nat.mul x y = x*y from fun _ _ => rfl]
  push_cast
  constructor <;> intro H <;> linarith only [H,congrArg (fun z : ℤ => z*m) e]
theorem fast_env (m d : ℕ) (x : Row) (k : ℕ) (l h : ℤ) :
    Fast4.env4 m d x k l h = env4 m d x k l h := by
  rw [Fast4.env4,env4,fast_up,fast_up]
theorem fast_part (m d : ℕ) (x : Row) (k : ℕ) (p : ℤ) :
    Fast4.part4 m d x k p = part4 m d x k p := by
  rw [Fast4.part4,part4,fast_precise,fast_precise]
theorem fast_good (d : Data) (a b c : SideBox) (g D : I) (x : Row) :
    Fast4.goodRow d a b c g D x = goodRow d a b c g D x := by
  simp only [Fast4.goodRow, Fast4.angleCost, Fast4.checkAngles, Fast4.checkKnots, Fast4.checkJump,
    Fast4.enc4,Fast4.oneE4,fast_part,fast_env,fast_up]
  rfl
theorem fast_item (q : B4.Pack) (g : Account) (i : ℕ) :
    Fast4.bankItem q g i = bankItem q g i := by
  simp only [Fast4.bankItem, Fast4.basePage, Fast4.cellValid, fast_good]
  rfl

end
end T31.One.Lane.Fix
