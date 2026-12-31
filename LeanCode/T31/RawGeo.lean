module
public import T31.RawEncl
public import T31.GuardFix

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
def rateG (r u v : ℝ) := 2*(u^2-v^2)/(r^3*(u*v))
def curve1 (u v r : ℝ) := (detJet u v).d r
def curve2 (u v r : ℝ) := (detJet u v).dd r
structure Angles (f : Row) (k : ℕ) (r u v D : ℝ) : Prop where
  sum : D*qSum r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v) ≤ coefR (f k)
  own : Encl f (k+1) (D*qOwn r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v))
  oth : Encl f (k+3) (D*qOther r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v))
  end0 : Encl f (k+5) (D*qOther r (Jet.dot.v v) (Jet.dot.v u) (Lane.gram r u v))
structure Envelope (f : Row) (r u v F : ℝ) where
  (gl gh dl dh el eh il ih : ℝ)
  r1 : Encl f 1 F
  r2 : Encl f 3 (F/(u*v))
  gp : Parts f 5 gl
  gn : Parts f 7 (-gl)
  hp : Parts f 9 gh
  hn : Parts f 11 (-gh)
  lg : gl ≤ F*rateG r u v
  hg : F*rateG r u v ≤ gh
  a0 : Angles f 13 r u v il
  a1 : Angles f 20 r u v ih
  li : ih ≤ F/detR r u v
  hi : F/detR r u v ≤ il
  y : Encl f 27 (F*Jet.dot.v u)
  z : Encl f 29 (F*Jet.dot.v v)
  d : Encl f 31 (F*detR r u v)
  d0 : Parts f 33 dl
  d1 : Parts f 35 dh
  ld : dl ≤ F*(2*curve1 u v r)
  hd : F*(2*curve1 u v r) ≤ dh
  e0 : Parts f 37 el
  e1 : Parts f 39 eh
  le : el ≤ F*curve2 u v r
  he : F*curve2 u v r ≤ eh

def Abacus (f : Row) (L H r u v : ℝ) :=
  Triangle r u v ∧ ∃ F, factor L H ≤ F ∧ Nonempty (Envelope f r u v F)
variable {v b p q e a w k n i j l h : ℕ} {x y t s : ℝ} {f : Row}

theorem Encl.raise (u : Encl f k x) (w : ℕ) (b : 0≤x) (a : y≤rdS w) :
    IsCost (pmul f k w U) (diff w U) (y*x) :=
  le_trans (mul_le_mul_of_nonneg_right a b) (u.uprod w)

theorem pos_dot (u : ℝ) (p : u ∈ Icc (0.519:ℝ) 1.0623) : 0≤Jet.dot.v u := by
  change 0 ≤ 1 - u^2/2
  nlinarith [p.1,p.2]

end
end T31.One.Lane.Fix
