module
public import T31.NodeAnalysis9
public import T31.LaneSupport

@[expose] public section
/-! # The lifted corner test on one cell, and the support inequality of the face domain -/
namespace T31.Node
open T31.Face
noncomputable section
set_option maxHeartbeats 1500000

/-- `H` as a function of the first chord, with its two derivatives. -/
def Hd (y z x : ℝ) : ℝ :=
  (285975/1000000) * (4*x*(y^2+z^2) - 4*x^3) - 2*x*y^2*z^2
def Hdd (y z x : ℝ) : ℝ :=
  (285975/1000000) * (4*(y^2+z^2) - 12*x^2) - 2*y^2*z^2

theorem H_at (y z x : ℝ) : HasDerivAt (fun x => -H x y z) (-Hd y z x) x := by
  have p2 : HasDerivAt (fun x : ℝ => x^2) (2*x) x := by simpa using hasDerivAt_pow 2 x
  have p4 : HasDerivAt (fun x : ℝ => (x^2)^2) (4*x^3) x := by
    have h := p2.fun_pow 2
    refine h.congr_deriv ?_
    push_cast
    ring
  have h := (((((((p2.mul_const (y^2)).add_const (y^2*z^2)).add (p2.const_mul (z^2))).const_mul 2).sub p4).sub_const
    ((y^2)^2)).sub_const ((z^2)^2)).const_mul (285975/1000000 : ℝ)
  have g := (h.sub ((p2.mul_const (y^2)).mul_const (z^2))).neg
  refine HasDerivAt.congr_deriv (f := fun x => -H x y z) (g.congr_of_eventuallyEq ?_) ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    simp only [H, Pi.neg_apply, Pi.sub_apply, Pi.add_apply]
  · unfold Hd
    ring

theorem Hd_at (y z x : ℝ) : HasDerivAt (fun x => -Hd y z x) (-Hdd y z x) x := by
  have p1 : HasDerivAt (fun x : ℝ => x) 1 x := hasDerivAt_id' x
  have p3 : HasDerivAt (fun x : ℝ => x^3) (3*x^2) x := by simpa using hasDerivAt_pow 3 x
  have h := (((p1.const_mul 4).mul_const (y^2+z^2)).sub (p3.const_mul 4)).const_mul (285975/1000000 : ℝ)
  have g := (h.sub (((p1.const_mul 2).mul_const (y^2)).mul_const (z^2))).neg
  refine HasDerivAt.congr_deriv (f := fun x => -Hd y z x) (g.congr_of_eventuallyEq ?_) ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    simp only [Hd, Pi.neg_apply, Pi.sub_apply]
  · unfold Hdd
    ring

def Chord (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 10623/10000

theorem Hdd_le {x y z : ℝ} (hx : Chord x) (hy : Chord y) (hz : Chord z) : -Hdd y z x ≤ 4 := by
  have sq {t : ℝ} (h : Chord t) : 0 ≤ t^2 ∧ t^2 ≤ 11285/10000 :=
    ⟨sq_nonneg t, by nlinarith [h.1, h.2]⟩
  obtain ⟨_,a⟩ := sq hx
  obtain ⟨b,c⟩ := sq hy
  obtain ⟨d,e⟩ := sq hz
  unfold Hdd
  nlinarith [mul_nonneg b (by linarith : (0:ℝ) ≤ 11439/10000 - z^2),
    mul_nonneg d (by linarith : (0:ℝ) ≤ 11439/10000 - y^2)]

theorem H_curved {a b y z : ℝ} (ab : a < b) (ha : 0 ≤ a) (hb : b ≤ 10623/10000)
    (hy : Chord y) (hz : Chord z) : Curved (fun x => -H x y z) a b 4 :=
  curved_of_deriv ab (fun s _ => H_at y z s) (fun s _ => Hd_at y z s)
    fun _ hs => Hdd_le ⟨ha.trans hs.1, hs.2.trans hb⟩ hy hz

theorem Curved.lift {f g : ℝ → ℝ} {a b K L β : ℝ} (hβ : 0 ≤ β)
    (hf : Curved f a b K) (hg : Curved g a b L) : Curved (fun x => f x + β*g x) a b (K+β*L) := by
  intro t ht
  have p := hf t ht
  have q := mul_le_mul_of_nonneg_left (hg t ht) hβ
  simp only [lerp] at *
  linarith

theorem H_turn (x y z : ℝ) : H x y z = H y z x := by unfold H; ring

def Segment.span (I : Segment) (h : I.Valid) : Interval := ⟨I.lo, I.hi, h.2.1⟩
theorem Segment.chord {I : Segment} (h : I.Valid) {x : ℝ} (m : I.inside x) : Chord x :=
  ⟨by linarith [h.1, m.1], m.2.trans h.2.2⟩

theorem Upper.curved {I : Segment} {f : ℝ → ℝ} {k : ℝ} (h : I.Valid) (u : Upper I f k) :
    Curved f I.lo I.hi k := by
  obtain ⟨g,hg⟩ := u
  exact Jet.curved h.2.1 (fun x hx => (hg x hx).1.symm) (fun x hx => (hg x hx).2.1)
    (fun x hx => (hg x hx).2.2)

theorem lifted : Lifted := by
  intro X Y Z F a b c β T vX vY vZ ha hb hc hβ curves corners x y z hx hy hz hH
  obtain ⟨c1,c2,c3⟩ := curves
  let Φ : Surface := fun x y z => F x y z + β*(-H x y z)
  have k1 (y z : ℝ) (hy : Y.inside y) (hz : Z.inside z) :
      Curved (fun x => Φ x y z) X.lo X.hi (a+β*4) :=
    Curved.lift hβ ((c1 y z hy hz).curved vX)
      (H_curved vX.2.1 (by linarith [vX.1]) vX.2.2 (Segment.chord vY hy) (Segment.chord vZ hz))
  have k2 (x z : ℝ) (hx : X.inside x) (hz : Z.inside z) :
      Curved (fun y => Φ x y z) Y.lo Y.hi (b+β*4) := by
    have h := Curved.lift hβ ((c2 x z hx hz).curved vY)
      (H_curved vY.2.1 (by linarith [vY.1]) vY.2.2 (Segment.chord vZ hz) (Segment.chord vX hx))
    simpa only [Φ, H_turn x _ z] using h
  have k3 (x y : ℝ) (hx : X.inside x) (hy : Y.inside y) :
      Curved (fun z => Φ x y z) Z.lo Z.hi (c+β*4) := by
    have h := Curved.lift hβ ((c3 x y hx hy).curved vZ)
      (H_curved vZ.2.1 (by linarith [vZ.1]) vZ.2.2 (Segment.chord vX hx) (Segment.chord vY hy))
    simpa only [Φ, ← H_turn _ x y] using h
  have err (I : Segment) (h : I.Valid) {k : ℝ} (hk : 0 ≤ k) :
      (I.span h).err (k+β*4) = I.fee k + β*I.pen := by
    simp only [Interval.err, Segment.span, Segment.fee, Segment.pen]
    rw [max_eq_right (by positivity)]
    ring
  have main : T + β*H x y z ≤ F x y z := by
    have low := Interval.lower (I := Z.span vZ) (f := fun z => Φ x y z) (t := z)
      (m := T + Z.fee c + β*Z.pen) hz (k3 x y hx hy) ?_
    · rw [err Z vZ hc] at low
      dsimp only [Φ] at low
      linarith
    intro z' hz'
    have iz : Z.inside z' := Interval.tip_mem (I := Z.span vZ) hz'
    have low := Interval.lower (I := Y.span vY) (f := fun y => Φ x y z') (t := y)
      (m := T + Z.fee c + β*Z.pen + Y.fee b + β*Y.pen) hy (k2 x z' hx iz) ?_
    · rw [err Y vY hb] at low
      linarith
    intro y' hy'
    have iy : Y.inside y' := Interval.tip_mem (I := Y.span vY) hy'
    have low := Interval.lower (I := X.span vX) (f := fun x => Φ x y' z') (t := x)
      (m := T + Z.fee c + β*Z.pen + Y.fee b + β*Y.pen + X.fee a + β*X.pen) hx (k1 y' z' iy iz) ?_
    · rw [err X vX ha] at low
      linarith
    intro x' hx'
    have e := corners x' y' z' hx' hy' hz'
    dsimp only [Φ]
    linarith
  linarith [mul_nonneg hβ hH]

theorem supportOK : SupportOK := by
  intro x y z h
  have g := (One.Lane.support_det h).1
  have e : One.Lane.slack x y z = H x y z := by
    simp only [One.Lane.slack, One.Lane.gram, Δ, Jet.dot, H]
    ring
  exact e ▸ g
end
end T31.Node
