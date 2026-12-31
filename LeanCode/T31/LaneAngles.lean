module
public import T31.LaneCurves

@[expose] public section
/-! Univariate chord curvatures with the common determinant factored out.
The variables x,y,z are the three pairwise
products, and r is the chord belonging to x. -/
namespace T31.One.Lane
open Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1300000

def betaR (r : ℝ) := r*(1-r^2/4)
def betaD (r : ℝ) := 1-3*r^2/4

def pOther (r y z : ℝ) := -(z-Jet.dot.v r*y)/betaR r

def qOther (r y z G : ℝ) :=
  -r*y/betaR r - pOther r y z * betaD r / betaR r -
    pOther r y z * r * (Jet.dot.v r-y*z)/G

def qOwn (r y z G : ℝ) := 1-r^2*(Jet.dot.v r-y*z)/G
def qSum (r y z G : ℝ) :=
  let x := Jet.dot.v r
  1 - (y+z)*(1+x+r^2)/(1+x)^2 - r^2*(1+x-y-z)*(x-y*z)/((1+x)*G)

theorem beta_id (r : ℝ) : 1 - (Jet.dot.v r)^2 = r*betaR r := by
  dsimp [Jet.dot,betaR];ring
theorem beta_pos {r : ℝ} (p : 0 < r) (q : r < 2) : 0 < betaR r :=
  mul_pos p (by nlinarith)

theorem qOwn_id {r u v : ℝ} (h : 0 < gram r u v) :
    detR r u v * (angOwn u v).dd r =
      qOwn r (Jet.dot.v u) (Jet.dot.v v) (gram r u v) := by
  have g : 0 < Δ (Jet.dot.v r) (Jet.dot.v u) (Jet.dot.v v) := h
  have d := Real.sqrt_pos.mpr g
  simp only [angOwn,Jet.comp,Jet.own,detR,gram,qOwn,show Jet.dot.d r = -r from rfl,
    show Jet.dot.dd r = -1 from rfl]
  field_simp
  ring

private theorem other_algebra (r y z G D : ℝ) (hr : 0 < r) (rb : r < 2)
    (hg : 0 < G) (hd : 0 < D) :
    let x := Jet.dot.v r
    D * ((((x*y-z)*(z*y-x)*(1-x^2) - (2*x*(x*y-z)+y*(1-x^2))*G) /
      ((1-x^2)^2*(G*D))) * (-r)^2 + (z-x*y)/((1-x^2)*D)*(-1)) = qOther r y z G := by
  have b := beta_pos hr rb
  dsimp only
  rw [beta_id]
  unfold qOther pOther
  field_simp
  dsimp [Jet.dot,betaR,betaD]
  ring

theorem qOther_id {r u v : ℝ} (hr : 0 < r) (rb : r < 2) (h : 0 < gram r u v) :
    detR r u v * (angOff u v).dd r =
      qOther r (Jet.dot.v u) (Jet.dot.v v) (gram r u v) := by
  have rot : Δ (Jet.dot.v u) (Jet.dot.v r) (Jet.dot.v v) = gram r u v := by
    unfold gram Δ; ring
  simp only [angOff,Jet.comp,Jet.off,rot]
  exact other_algebra r _ _ _ _ hr rb h (Real.sqrt_pos.mpr h)

theorem qSum_id {r : ℝ} (hr : 0 < r) (rb : r < 2) (y z G : ℝ) (hg : 0 < G) :
    qOwn r y z G + qOther r y z G + qOther r z y G = qSum r y z G := by
  have b := beta_pos hr rb
  have d : 0 < 1+Jet.dot.v r := by dsimp [Jet.dot]; nlinarith
  unfold qOwn qOther qSum pOther
  dsimp only
  field_simp
  dsimp [Jet.dot,betaR,betaD]
  ring

theorem sum_cap (x y z : ℝ) : -(1+x-y-z)*(x-y*z) ≤ ((1-y)*(1-z))^2/4 := by
  nlinarith only [sq_nonneg (2*(x-y*z)+(1-y)*(1-z))]

theorem weighted_q (a b c m x y z : ℝ) :
    a*x+b*y+c*z = m*(x+y+z)+(a-m)*x+(b-m)*y+(c-m)*z := by ring
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
