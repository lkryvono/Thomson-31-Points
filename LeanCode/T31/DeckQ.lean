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
def qT (a b c : SideBox) (g : I) := mulI (mulI a.r (cof a b c)) (inverse g)
def qB (a : SideBox) := subI uno (quarter (mulI a.x (cst 300000000000)))
def qF (a : SideBox) := mulI (qB a) (inverse (iq a))
def qP (a b c : SideBox) := negI (mulI (cof c a b) (inverse (iq a)))
def qI (a b c : SideBox) (g : I) := subI uno (mulI a.r (qT a b c g))
def qJ (a b c : SideBox) (g : I) :=
   subI (subI (negI (mulI (mulI a.r b.t) (inverse (iq a)))) (mulI (qP a b c) (qF a)))
     (mulI (qP a b c) (qT a b c g))
def qL (a b c : SideBox) :=
  subI uno (mulI (mulI (mulI (Cert.addI b.t c.t) (Cert.addI (ia a) a.x)) (inverse (ia a))) (inverse (ia a)))
def qM (a b c : SideBox) :=
  let v := subI (subI (ia a) b.t) c.t
  minN (negI (mulI v (cof a b c))).h (quarter (square (mulI (subI uno b.t) (subI uno c.t)))).h
def qCap (a b c : SideBox) (g : I) :=
  Cert.addI (qL a b c) (mulI (mulI (mulI a.x (cst (qM a b c-big))) (inverse (ia a))) (inverse g))
def qS (a b c : SideBox) (g : I) :=
  minN (Cert.addI (Cert.addI (qI a b c g) (qJ a b c g)) (qJ a c b g)).h (qCap a b c g).h

theorem three : E (cst 300000000000) 3 3 := by
  have p := E.cst 3
  norm_num [unit] at p ⊢
  exact p

variable {r u v : ℝ} {a b c : SideBox} {D g : I}
theorem FieldBox.swap (p : FieldBox a b c g D r u v) : FieldBox a c b g D r v u := by
  have t := p.tri
  have e : Lane.gram r v u = Lane.gram r u v := by unfold Lane.gram Δ;ring
  refine ⟨p.x,p.z,p.y,p.r0,p.v0,p.u0,⟨t.start,t.stop,t.right,t.left,t.mid,t.hi,t.lo,e.symm ▸ t.det⟩,
    ?_,?_,?_,p.lo⟩
  · rw [e];exact p.gi
  · unfold detR;rw [e];exact p.di
  unfold detR;rw [e];exact p.root

theorem FieldBox.qOwnI (p : FieldBox a b c g D r u v) :
    E (qI a b c g) (qOwn r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v))
      (1+11*(11*(122+122*122)*1000)) := by
  have h := one.sub (p.x.len.mul ((p.x.len.mul (cof_box p.x p.y p.z)).mul p.gi))
  rw [show qOwn r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v) = 1 - r * (r * (Jet.dot.v r - Jet.dot.v u * Jet.dot.v v) * (Lane.gram r u v)⁻¹) by unfold qOwn;ring]
  exact h

theorem FieldBox.qOtherI (p : FieldBox a b c g D r u v)
    (inv : E (inverse (iq a)) (betaR r)⁻¹ 10) :
    E (qJ a b c g) (qOther r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v))
      (11*122*10+(122+122*122)*10*((1+121*3)*10)+(122+122*122)*10*(11*(122+122*122)*1000)) := by
  have bi := one.sub (p.x.sq.mul three).half.half
  rw [show 1-r^2*3/2/2=betaD r by unfold betaD;ring] at bi
  have pi := ((cof_box p.z p.x p.y).mul inv).neg
  have T := (p.x.len.mul (cof_box p.x p.y p.z)).mul p.gi
  have H := ((((p.x.len.mul p.y.dot).mul inv).neg).sub (pi.mul (bi.mul inv))).sub (pi.mul T)
  convert H using 1 <;> try rfl
  unfold qOther pOther
  ring

end
end T31.One.Lane.Fix
