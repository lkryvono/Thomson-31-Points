module
public import T31.NodeSorted10
public import T31.DeckD
@[expose] public section
/-! # Second derivatives of the angles and of `D` as polynomials in the three cosines
`t` belongs to the moving side, `y z` to the two fixed sides, `g = D^2`. The sum of the three angles and `D` itself are
concave in every side in the range of the sides. -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false

/-- the cosine that belongs to a side -/
abbrev co (r : ℝ) : ℝ := Jet.dot.v r

def dq (t y z : ℝ) : ℝ := 1 + 2*t*y*z - t^2 - y^2 - z^2
def ownP (t y z : ℝ) : ℝ := (1-t)^2 - (y-z)^2
def offP (t y z : ℝ) : ℝ := (3*t-1)*(z-t*y)*dq t y z - 2*(y-t*z)*(1-t^2)*(1-y^2)

theorem co_def (r : ℝ) : co r = 1 - r^2/2 := rfl
theorem gram_dq (r u v : ℝ) : Lane.gram r u v = dq (co r) (co u) (co v) := by
  unfold Lane.gram Δ dq;ring
theorem det_sq {r u v : ℝ} (h : Triangle r u v) : detR r u v ^2 = dq (co r) (co u) (co v) := by
  rw [← gram_dq];exact Real.sq_sqrt h.det.le
theorem det_pos {r u v : ℝ} (h : Triangle r u v) : 0 < detR r u v := Real.sqrt_pos.mpr h.det

variable {r u v : ℝ}

theorem own_curve (h : Triangle r u v) :
    (angOwn u v).dd r = ownP (co r) (co u) (co v) / detR r u v ^3 := by
  have D := det_pos h
  have e := qOwn_id h.det
  have g := h.det
  rw [eq_div_iff (by positivity)]
  have s := Real.sq_sqrt g.le
  change detR r u v ^2 = _ at s
  calc (angOwn u v).dd r * detR r u v ^3 = (detR r u v * (angOwn u v).dd r) * detR r u v^2 := by ring
    _ = _ := by
      rw [e,s,qOwn,sub_mul,div_mul_cancel₀ _ g.ne']
      unfold Lane.gram Δ ownP
      simp only [co,show ∀ x, Jet.dot.v x = 1-x^2/2 from fun _ => rfl]
      ring

theorem off_curve (h : Triangle r u v) :
    (angOff u v).dd r * ((1-co r)*(1+co r)^2) = offP (co r) (co u) (co v) / detR r u v ^3 := by
  have D := det_pos h
  have e := qOther_id h.start h.stop h.det
  have g := h.det
  have r0 := h.start
  have b : 0 < 1-r^2/4 := by nlinarith only [h.start,h.stop]
  rw [eq_div_iff (by positivity)]
  have s := Real.sq_sqrt g.le
  change detR r u v ^2 = _ at s
  calc (angOff u v).dd r * ((1-co r)*(1+co r)^2) * detR r u v ^3 =
        (detR r u v * (angOff u v).dd r) * ((1-co r)*(1+co r)^2) * detR r u v^2 := by ring
    _ = _ := by
      rw [e,s]
      have q : qOther r (co u) (co v) (Lane.gram r u v) * ((1-co r)*(1+co r)^2) * Lane.gram r u v =
          2*((1-r^2/4)*r)^2*qOther r (co u) (co v) (Lane.gram r u v) * Lane.gram r u v := by
        rw [co_def r];ring
      have G : Lane.gram r u v = dq (1-r^2/2) (co u) (co v) := gram_dq ..
      rw [q]
      have key : ∀ β G y z a b n : ℝ, β ≠ 0 → G ≠ 0 →
          2*β^2*(-r*y/β - -(z-a*y)/β*b/β - -(z-a*y)/β*r*n/G)*G = 2*(-r*y*β*G + (z-a*y)*b*G + (z-a*y)*β*r*n) := by
        intro β G y z a b n h1 h2
        field_simp
        ring
      have c : (1-r^2/4)*r ≠ 0 := (mul_pos b r0).ne'
      have k := key ((1-r^2/4)*r) (Lane.gram r u v) (co u) (co v) (co r) (betaD r) (co r-co u*co v) c g.ne'
      unfold qOther pOther betaR
      rw [show r*(1-r^2/4) = (1-r^2/4)*r by ring]
      refine k.trans ?_
      rw [G]
      unfold offP dq betaD
      rw [co_def r]
      ring

/-- the range of the sides -/
def InR (r : ℝ) : Prop := 519/1000 ≤ r ∧ r ≤ 10623/10000

theorem InR.lo (h : InR r) : (4357/10000:ℝ) ≤ co r := by
  rw [co_def];nlinarith only [h.1,h.2]
theorem InR.hi (h : InR r) : co r ≤ 8654/10000 := by
  rw [co_def];nlinarith only [h.1,h.2]

theorem det_dd (h : Triangle r u v) : (detJet u v).dd r * detR r u v ^3 =
    dq (co r) (co u) (co v) * (co r-co u*co v) - 2*(1-co r)*((1-co u^2)*(1-co v^2)) := by
  have D := det_pos h
  have g := h.det
  have s := Real.sq_sqrt g.le
  change detR r u v ^2 = _ at s
  have e : (detJet u v).dd r = halfCurve r u v/detR r u v - (halfGrad r u v)^2/(detR r u v)^3 := rfl
  rw [e,sub_mul,div_mul_cancel₀ _ (by positivity),
    show halfCurve r u v/detR r u v*detR r u v^3 = halfCurve r u v*detR r u v^2 by field_simp,s,gram_dq]
  unfold halfCurve halfGrad dq
  simp only [show ∀ x, Jet.dot.v x = 1-x^2/2 from fun _ => rfl]
  ring

theorem det_concave (h : Triangle r u v) (R : InR r) (U : InR u) (V : InR v) :
    (detJet u v).dd r ≤ 0 := by
  have D := pow_pos (det_pos h) 3
  have g := h.det
  rw [gram_dq] at g
  refine le_of_mul_le_mul_right ?_ D
  rw [det_dd h,zero_mul]
  have t0 := R.lo;have t1 := R.hi
  generalize co r = t at *
  generalize co u = y at *
  generalize co v = z at *
  have G : dq t y z ≤ 16*(1-t)^2 := by
    have : dq t y z = (1-t^2) - (1-t^2)*y^2 - (z-t*y)^2 := by unfold dq;ring
    have p : 0 ≤ (1-t^2)*y^2 := mul_nonneg (by nlinarith only [t0,t1]) (sq_nonneg _)
    have q : 1-t^2 ≤ 16*(1-t)^2 := by nlinarith only [t0,t1]
    linarith only [this,p,q,sq_nonneg (z-t*y)]
  have e : (1-y^2)*(1-z^2) = dq t y z + (t-y*z)^2 := by unfold dq;ring
  rw [e]
  generalize dq t y z = q at *
  generalize t-y*z = n at *
  have t2 : 0 < 1-t := by linarith only [t1]
  have k : 0 ≤ 8*(1-t)*(2*(1-t)*(q+n^2)-q*n) := by
    have := mul_nonneg g.le (sub_nonneg.mpr G)
    nlinarith only [this,sq_nonneg (4*(1-t)*n-q)]
  have := nonneg_of_mul_nonneg_right k (by positivity)
  linarith only [this]

def sumP (t y z : ℝ) : ℝ :=
  (1+t)^2*ownP t y z - (y+z)*((3-t)*dq t y z - 2*(1-t^2)*(t-y*z))

theorem sum_poly (t y z : ℝ) :
    (1-t)*((1+t)-(y+z)^2/2)*sumP t y z =
      dq t y z*((1-t)^2*((1+t)^2-3*(1+t)*(y+z)+(y+z)^3)) -
        (1+t)/2*(y-z)^2*((1-t)*((1+t)-(y+z))^2*((1+t)+(y+z))) := by
  unfold sumP ownP dq;ring

theorem sum_neg {t y z : ℝ} (t0 : 4357/10000 ≤ t) (t1 : t ≤ 8654/10000) (y0 : 4357/10000 ≤ y) (y1 : y ≤ 8654/10000)
    (z0 : 4357/10000 ≤ z) (z1 : z ≤ 8654/10000) (g : 0 < dq t y z) : sumP t y z ≤ 0 := by
  have a : 0 < 1-t := by linarith only [t1]
  have b : 0 < (1+t)-(y+z)^2/2 := by
    have e : dq t y z = (1-t)*((1+t)-(y+z)^2/2) - (1+t)/2*(y-z)^2 := by unfold dq;ring
    have : 0 < (1-t)*((1+t)-(y+z)^2/2) := by
      have := mul_nonneg (show 0 ≤ (1+t)/2 by linarith only [t0]) (sq_nonneg (y-z))
      linarith only [e,this,g]
    exact (pos_iff_pos_of_mul_pos this).mp a
  have c : (1+t)^2-3*(1+t)*(y+z)+(y+z)^3 ≤ 0 := by
    have p0 : 8714/10000 ≤ y+z := by linarith only [y0,z0]
    have p1 : y+z ≤ 17308/10000 := by linarith only [y1,z1]
    generalize y+z = p at *
    have p2 : 0 ≤ p := by linarith only [p0]
    have w : p^3 ≤ (52640/10000)*p - 39240/10000 := by
      have q := mul_nonneg (mul_nonneg (sub_nonneg.mpr p0) (sub_nonneg.mpr p1)) (show 0 ≤ p+26022/10000 by linarith)
      nlinarith only [q,p0,p1]
    nlinarith only [w,p0,p1,t0,t1,mul_nonneg (sub_nonneg.mpr p0) (sub_nonneg.mpr t0),
      mul_nonneg (sub_nonneg.mpr t0) (sub_nonneg.mpr t1),mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr t1),
      mul_nonneg (sub_nonneg.mpr p0) (sub_nonneg.mpr t1),mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr t0)]
  have e := sum_poly t y z
  have m : (1-t)*((1+t)-(y+z)^2/2)*sumP t y z ≤ 0 := by
    rw [e]
    have m1 := mul_nonneg g.le (mul_nonneg (sq_nonneg (1-t)) (neg_nonneg.mpr c))
    have m2 : 0 ≤ (1+t)/2*(y-z)^2*((1-t)*((1+t)-(y+z))^2*((1+t)+(y+z))) := by
      have : 0 ≤ (1+t)+(y+z) := by linarith only [t0,y0,z0]
      have : 0 ≤ 1+t := by linarith only [t0]
      positivity
    linarith only [m1,m2]
  by_contra h
  exact absurd m (not_le.mpr (mul_pos (mul_pos a b) (not_le.mp h)))

theorem sum_concave (h : Triangle r u v) (R : InR r) (U : InR u) (V : InR v) :
    (angOwn u v).dd r + (angOff u v).dd r + (angOff v u).dd r ≤ 0 := by
  have h' : Triangle r v u := ⟨h.start,h.stop,h.right,h.left,h.mid,h.hi,h.lo,by
    rw [show Lane.gram r v u = Lane.gram r u v by unfold Lane.gram Δ;ring];exact h.det⟩
  have D := pow_pos (det_pos h) 3
  have sw : detR r v u = detR r u v := by
    unfold detR;rw [show Lane.gram r v u = Lane.gram r u v by unfold Lane.gram Δ;ring]
  have o := own_curve h
  have p := off_curve h
  have q := off_curve h'
  rw [sw] at q
  have g := h.det
  rw [gram_dq] at g
  have s := sum_neg R.lo R.hi U.lo U.hi V.lo V.hi g
  have t0 := R.lo;have t1 := R.hi
  generalize co r = t at *
  generalize co u = y at *
  generalize co v = z at *
  have a : 0 < 1-t := by linarith only [t1]
  have b : 0 < 1+t := by linarith only [t0]
  have k : 0 < (1-t)*(1+t)^2 := by positivity
  refine le_of_mul_le_mul_right ?_ k
  rw [zero_mul,add_mul,add_mul,p,q,o]
  have e : ownP t y z/detR r u v^3*((1-t)*(1+t)^2) + offP t y z/detR r u v^3 + offP t z y/detR r u v^3 =
      (1-t)*(sumP t y z/detR r u v^3) := by
    unfold ownP offP sumP ownP dq;field_simp;ring
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos a.le (div_nonpos_of_nonpos_of_nonneg s D.le)

end
end T31.Node
