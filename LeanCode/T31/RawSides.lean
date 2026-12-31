module
public import T31.RawAngle

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
variable {r u v F W : ℝ} {a b c : Fees ℝ} {k n p z w y x j l m : ℕ} {d : Data} {f : Row}
theorem at_two_lin {x x0 x1 t s : ℝ} {a b k : ℕ} (e : x0≤x) (g : x≤x1)
    (h : AtFee a k (x0*t+s)) (i : AtFee b k (x1*t+s)) : AtFee (max a b) k (x*t+s) :=
  at_two h i ((linear e g t).imp (fun w => add_le_add_left w s) (fun w => add_le_add_left w s))

theorem Envelope.cross (P : Envelope f r u v F) (T : Triangle r u v)
    (B : Fixed b u w) (C : Fixed c v y) :
    AtFee (max (ivG 1 f 5 (at56 w 6) (at56 w 7) + ivG 1 f 7 (at56 y 6) (at56 y 7))
      (ivG 1 f 9 (at56 w 6) (at56 w 7) + ivG 1 f 11 (at56 y 6) (at56 y 7))) 2
      (F*otherCharge b c r u v) := by
  have E : F*otherCharge b c r u v = F*rateG r u v*(u*b.halfW-v*c.halfW)+0 := by
    unfold otherCharge rateG
    have := T.start
    have := T.left
    have := T.right
    field_simp
    ring
  rw [E]
  apply at_two_lin P.lg P.hg
  · apply AtFee.mono ((P.gp.iv B.wl B.wh).add (P.gn.iv C.wl C.wh))
    exact le_of_eq (by ring)
  apply AtFee.mono ((P.hp.iv B.wl B.wh).add (P.hn.iv C.wl C.wh))
  exact le_of_eq (by ring)

def shape (f : Row) (k z w y : ℕ) :=
  ivG 1 f k (at56 z 0) (at56 z 1) +
  offG 1 f k (at56 w 0) (at56 w 1) (at56 w 5) +
  offG 1 f k (at56 y 0) (at56 y 1) (at56 y 4)

theorem shape_ok (V : Parts f k W) (P : Encl f 1 F)
    (A : Fixed a r z) (B : Fixed b u w) (C : Fixed c v y) (g : 0 ≤ F) :
    AtFee (shape f k z w y) 5 (W*(a.z+b.z+c.z) + (-F*b.v-F*c.u)) := by
  have s := (V.iv A.lo A.hi).add (V.off P B.lo B.hi _ (digits56 w 5))
  have p := mul_le_mul_of_nonneg_left B.bl g
  have q := mul_le_mul_of_nonneg_left C.al g
  apply AtFee.mono (s.add (V.off P C.lo C.hi _ (digits56 y 4)))
  unfold fld at p q
  linarith only [p,q]

theorem Envelope.d2 (P : Envelope f r u v F) (g : 0 ≤ F)
    (A : Fixed (fees d n r) r z) (B : Fixed b u w) (C : Fixed c v y)
    (eq : fees d n r = sample (jetForm d n k) r) :
    AtFee (max (shape f 37 z w y) (shape f 39 z w y)) 5 (F*heightCharge (jetForm d n k) b c r u v) := by
  apply AtFee.mono (at_two_lin P.le P.he (shape_ok P.e0 P.r1 A B C g) (shape_ok P.e1 P.r1 A B C g))
  rw [eq]
  simp only [heightCharge,sample,curve2]
  exact le_of_eq (by ring)

end
end T31.One.Lane.Fix
