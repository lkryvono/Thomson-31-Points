module
public import T31.GripD
public import T31.DeckS

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def checkAngles (m d : ℕ) (f : Row) (k : ℕ) (S : ℕ) (q x y : I) :=
   up4 m d (f k) (sraw S) && enc4 m d f (k+1) q && enc4 m d f (k+3) x &&
     enc4 m d f (k+5) y
def angleCost (a b c : SideBox) (g : I) (f : Row) (k D : ℕ) :=
   checkAngles (amp a) (denD D) f k (qS a b c g) (qI a b c g) (qJ a b c g) (qJ a c b g)
variable {r u v : ℝ} {a b c : SideBox} {D g : I} {f : Row} {k n : ℕ}
theorem FieldBox.angle (p : FieldBox a b c g D r u v) (w : Invs a b c r u v)
    (x : qM a b c-big≤10^18) (b0 : big<n) (test : angleCost a b c g f k n = true) :
    Angles f k r u v (flatC a/val n) := by
  simp only [angleCost,checkAngles,Bool.and_eq_true] at test
  obtain ⟨⟨⟨e0,e1⟩,e2⟩,e3⟩ := test
  have E := scaleD a b0
  have B := E.upper e0
  rw [val_av] at B
  have C := p.swap.qOtherI w.beta
  rw [show Lane.gram r v u = Lane.gram r u v by unfold Lane.gram Δ;ring] at C
  exact ⟨(mul_le_mul_of_nonneg_left (p.qSumI w x) E.nn).trans B,E.enc e1 p.qOwnI.toEnc,
    E.enc e2 (p.qOtherI w.beta).toEnc,E.enc e3 C.toEnc⟩

theorem FieldBox.den_order (p : FieldBox a b c g D r u v) :
    big<D.h ∧ flatC a / val D.h ≤ flatC a / detR r u v ∧ flatC a / detR r u v ≤ flatC a / val D.l := by
  have e := val_pos p.lo
  have h := p.root.lo
  have z := p.root.hi
  have u := (e.trans_le h).trans_le z
  have p0 := (scaleC a).nn
  exact ⟨((show val big < val D.h → big<D.h by intro W; rw [val,val,div_lt_div_iff_of_pos_right scale_pos,sub_lt_sub_iff_right,Nat.cast_lt] at W;exact W) (by rw [show val big=0 by simp [val]];exact u : val big < val D.h)),div_le_div_of_nonneg_left p0 (e.trans_le h) z,
    div_le_div_of_nonneg_left p0 e h⟩

end
end T31.One.Lane.Fix
