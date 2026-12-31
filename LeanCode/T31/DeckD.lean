module
public import T31.DeckI

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def gI (a b c : SideBox) := g1iv a b c (inverse (ip b c))
def cosI (a b c : SideBox) := divI (mulI (subI (Cert.addI b.x c.x) a.x) (inverse (ip b c)))
def d1I (a b c : SideBox) (D : I) := mulI (mulI a.r (cof a b c)) (inverse D)
def d2I (a b c : SideBox) (D g : I) :=
  mulI (subI (subI (cof a b c) a.x) (mulI (mulI a.x (square (cof a b c))) (inverse g))) (inverse D)
structure Derivs (a b c : SideBox) (D g : I) (r u v : ℝ) : Prop where
  gi : Enc (gI a b c) (rateG r u v)
  cos : Enc (cosI a b c) (cosE r u v/2)
  d1 : Enc (d1I a b c D) (curve1 u v r)
  d2 : Enc (d2I a b c D g) (curve2 u v r)

variable {r u v : ℝ} {a b c : SideBox} {D g : I}
theorem det_square (e : 0 < Lane.gram r u v) : detR r u v ^ 2 = Lane.gram r u v :=
  Real.sq_sqrt e.le

theorem det_curve (e : 0 < Lane.gram r u v) :
    curve2 u v r = ((Jet.dot.v r-Jet.dot.v u*Jet.dot.v v)-r^2-
    r^2*(Jet.dot.v r-Jet.dot.v u*Jet.dot.v v)^2*(Lane.gram r u v)⁻¹)*(detR r u v)⁻¹ := by
  change halfCurve r u v/detR r u v - (halfGrad r u v)^2/(detR r u v)^3 = _
  unfold halfCurve halfGrad
  rw [← det_square e]
  have h : detR r u v ≠ 0 := (Real.sqrt_pos.mpr e).ne'
  field_simp [h]

theorem FieldBox.derivs (p : FieldBox a b c g D r u v) (w : Invs a b c r u v) :
    Derivs a b c D g r u v := by
  have K := cof_box p.x p.y p.z
  constructor
  · have F := (((two.mul (p.y.sq.sub p.z.sq)).mul w.cube).mul w.ij).toEnc
    rw [show rateG r u v = 2*(u^2-v^2)*(r^2*r)⁻¹*(u*v)⁻¹ by
      unfold rateG;rw [div_eq_mul_inv,mul_inv,← pow_succ];ring]
    exact F
  · rw [cosE,div_eq_mul_inv]
    exact ((((p.y.sq.add p.z.sq).sub p.x.sq).mul w.ij).half).toEnc
  · change Enc _ (halfGrad r u v/detR r u v)
    rw [halfGrad,div_eq_mul_inv,mul_comm _ r]
    exact ((p.x.len.mul K).mul p.di).toEnc
  rw [det_curve p.tri.det]
  exact (((K.sub p.x.sq).sub ((p.x.sq.mul K.sq).mul p.gi)).mul p.di).toEnc

end
end T31.One.Lane.Fix
