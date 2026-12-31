module
public import T31.GripJ
public import T31.GripA

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
def goodRow (d : Data) (a b c : SideBox) (g D : I) (f : Row) :=
  let m := amp a
  let i := gI a b c
  let v := d1I a b c D
  let w := d2I a b c D g
  safeD a b c && Nat.ble (qM a b c-big) (10^18) &&
    oneE4 m denC f 1 && enc4 m denC f 3 (inverse (ip b c)) &&
    part4 m denC f 5 (sraw i.l) && part4 m denC f 7 (-(sraw i.l)) &&
    part4 m denC f 9 (sraw i.h) && part4 m denC f 11 (-(sraw i.h)) &&
    angleCost a b c g f 13 D.l && angleCost a b c g f 20 D.h &&
    enc4 m denC f 27 b.t && enc4 m denC f 29 c.t && enc4 m denC f 31 D &&
    part4 m denC f 33 (2*sraw v.l) && part4 m denC f 35 (2*sraw v.h) &&
    part4 m denC f 37 (sraw w.l) && part4 m denC f 39 (sraw w.h) && checkKnots d f a b c D

variable {r u v : ℝ} {a b c : SideBox} {D g : I} {d : Data} {f : Row}
theorem FieldBox.good (p : FieldBox a b c g D r u v) (t : goodRow d a b c g D f = true) :
    Geom d f (val a.r.l) (val a.r.h) r u v := by
  simp only [goodRow,Bool.and_eq_true,Nat.ble_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,e7⟩,e8⟩,e9⟩,e10⟩,e11⟩,e12⟩,e13⟩,e14⟩,e15⟩,e16⟩,e17⟩ := t
  have inv := p.invs e0
  have Y := p.derivs inv
  have E := scaleC a
  obtain ⟨b0,b1,b2⟩ := p.den_order
  have g0 := E.parts e4
  have g1 := E.parts e5
  have g2 := E.parts e6
  have g3 := E.parts e7
  have d0 := E.parts e13
  have d1 := E.parts e14
  have l0 := E.parts e15
  have l1 := E.parts e16
  simp only [av_neg,av_double,val_av,mul_neg] at g0 g1 g2 g3 d0 d1 l0 l1
  have lo : a.r.l≤a.r.h := le_of_not_gt fun h =>
    (val_lt.mpr h).not_ge (p.x.len.lo.trans p.x.len.hi)
  refine ⟨⟨p.tri,flatC a,breadth a lo,⟨⟨_,_,_,_,_,_,_,_,E.one e2,?_,g0,g1,g2,g3,?_,?_,
    p.angle inv e1 p.lo e8,p.angle inv e1 b0 e9,b1,b2,E.enc e10 p.y.dot.toEnc,E.enc e11 p.z.dot.toEnc,
    E.enc e12 p.root.toEnc,d0,d1,?_,?_,l0,l1,?_,?_⟩⟩⟩,p.kink inv e17⟩
  · rw [div_eq_mul_inv]
    exact E.enc e3 inv.ij.toEnc
  · exact mul_le_mul_of_nonneg_left Y.gi.lo E.nn
  · exact mul_le_mul_of_nonneg_left Y.gi.hi E.nn
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Y.d1.lo (by norm_num)) E.nn
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Y.d1.hi (by norm_num)) E.nn
  · exact mul_le_mul_of_nonneg_left Y.d2.lo E.nn
  exact mul_le_mul_of_nonneg_left Y.d2.hi E.nn

end
end T31.One.Lane.Fix
