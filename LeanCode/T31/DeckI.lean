module
public import T31.Deck4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def aboveI (a : I) := Nat.blt big a.l
def iq (a : SideBox) := Cert.mulI a.r (subI uno (quarter a.x))
def ia (a : SideBox) := Cert.addI uno a.t
def ib (a : SideBox) := Cert.mulI a.x a.r
def ip (a b : SideBox) := Cert.mulI a.r b.r
def safeD (a b c : SideBox) :=
  aboveI (iq a) && aboveI (ia a) && aboveI (ib a) && aboveI (ip b c)
variable {r u v : ℝ} {a b c : SideBox} {D g : I}
structure Invs (a b c : SideBox) (r u v : ℝ) : Prop where
  beta : E (inverse (iq a)) (betaR r)⁻¹ 10
  dot : E (inverse (ia a)) (1+Jet.dot.v r)⁻¹ 1
  cube : E (inverse (ib a)) (r^2*r)⁻¹ 10
  ij : E (inverse (ip b c)) (u*v)⁻¹ 10

theorem FieldBox.invs (p : FieldBox a b c g D r u v) (w : safeD a b c = true) :
    Invs a b c r u v := by
  simp only [safeD,aboveI,Bool.and_eq_true,Nat.blt_eq] at w
  have P := p.x.len.mul (one.sub p.x.sq.half.half)
  rw [show r^2/2/2 = r^2/4 by ring] at P
  have R := p.r0
  have c1 : 0.519 ≤ r := R.1
  have c2 : r ≤ 1.0623 := R.2
  have a1 : (0.25:ℝ) ≤ 1 - r^2/4 := by nlinarith only [c1,c2]
  have a2 : 0≤r := by linarith only [c1]
  have b1 : 0.519 ≤ u := p.u0.1
  have b2 : 0.519 ≤ v := p.v0.1
  have u0 : 0 ≤ u := by linarith only [b1]
  refine ⟨P.inv w.1.1.1 ?_,(one.add p.x.dot).inv w.1.1.2 ?_,(p.x.sq.mul p.x.len).inv w.1.2 ?_,
    (p.y.len.mul p.z.len).inv w.2 ?_⟩
  · have T := mul_le_mul c1 a1 (by norm_num : (0:ℝ)≤0.25) a2
    norm_num;linarith only [T]
  · rw [Nat.cast_one,one_mul];exact le_add_of_nonneg_right (pos_dot _ R)
  · have T := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.519) c1 2) c1 (by norm_num) (sq_nonneg _)
    norm_num;linarith only [T]
  have T := mul_le_mul b1 b2 (by norm_num : (0:ℝ)≤0.519) u0
  norm_num;linarith only [T]

theorem FieldBox.rotate (p : FieldBox a b c g D r u v) :
    FieldBox b c a g D u v r := by
  have t := p.tri
  obtain ⟨a1,a2,a3⟩ := p.u0.tri
  have e : Lane.gram u v r = Lane.gram r u v := by unfold Lane.gram Δ;ring
  refine ⟨p.y,p.z,p.x,p.u0,p.v0,p.r0,⟨a1,a2,t.right,t.start,a3,t.hi,t.mid,e.symm ▸ t.det⟩,
    ?_,?_,?_,p.lo⟩
  · rw [e];exact p.gi
  · rw [← det_cycle r];exact p.di
  rw [← det_cycle r];exact p.root

end
end T31.One.Lane.Fix
