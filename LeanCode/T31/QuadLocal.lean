module
public import T31.FaceAngle
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Adjacent fours, local analytic reduction. A side has an affine lower bound
for the radial price including transfer, an affine turn multiplier, and an
extra angular coefficient in addition to the common coefficient q. -/
noncomputable section
namespace T31.Quad
open Real CaseGeometry Face
set_option maxHeartbeats 1300000
def dot (r : ℝ) := 1-r^2/2
def det (r u v : ℝ) := Δ (dot r) (dot u) (dot v)
def α (r u v : ℝ) := angle (dot r) (dot u) (dot v)
def cap (c r u v : ℝ) := 4*r^2*u^2 - (r^2+u^2-v^2)^2 - c*r^2*u^2*v^2
def dc (c r u v : ℝ) := 2*r*(2*(u^2+v^2-r^2)-c*u^2*v^2)
theorem det_cap (r u v : ℝ) : det r u v = cap 1 r u v / 4 := by unfold det Δ dot cap; ring

structure Line where
  a : ℝ
  b : ℝ
  k : ℝ
  d : ℝ
  w : ℝ
def Line.phi (i : Line) (r : ℝ) := i.a + i.b*r
def Line.turn (i : Line) (r : ℝ) := i.k + i.d*r
def Line.term (i : Line) (r u v : ℝ) :=
  i.phi r + i.turn r * (r^2-u^2-v^2) / (2*u*v)
def Line.side (i : Line) (q r u v : ℝ) := i.term r u v + (q + i.w)*α r u v

def value (i j k : Line) (q c m r u v : ℝ) :=
  i.side q r u v + j.side q u v r + k.side q v r u - m * cap c r u v

def own (i : Line) (r u v : ℝ) :=
  i.b + (i.d * (r^2-u^2-v^2) + 2*i.turn r * r) / (2*u*v)
def off (j : Line) (r u v : ℝ) :=
  j.turn u * (r^2+u^2-v^2) / (2*r^2*v)
def aw (i j k : Line) (q r u v : ℝ) :=
  r * (i.w + (q*(u^2+v^2-r^2) - (j.w*(dot v-dot r*dot u) + k.w*(dot u-dot r*dot v))*4/r^2) / (4-r^2))
def grad (i j k : Line) (q c m r u v : ℝ) :=
  own i r u v - off j r u v - off k r v u + aw i j k q r u v / √(det r u v) - m * dc c r u v

theorem rotate (i j k : Line) (q c m r u v : ℝ) :
    value j k i q c m u v r = value i j k q c m r u v := by
  have e : cap c u v r = cap c r u v := by unfold cap; ring
  rw [value,value,e]; ring

theorem dcap (c r u v : ℝ) : HasDerivAt (fun t => cap c t u v) (dc c r u v) r := by
  have p := deriv_sq r
  have h := ((((p.const_mul 4).mul_const (u^2)).sub (((p.add_const (u^2)).sub_const (v^2)).pow 2)).sub
    (((p.const_mul c).mul_const (u^2)).mul_const (v^2)))
  convert! h using 1
  unfold dc; ring

theorem dterm (i : Line) (r u v : ℝ) : HasDerivAt (fun t => i.term t u v) (own i r u v) r := by
  have p := hasDerivAt_id' r
  have h := ((p.const_mul i.b).const_add i.a).add
    ((((p.const_mul i.d).const_add i.k).mul (((deriv_sq r).sub_const (u^2)).sub_const (v^2))).div_const (2*u*v))
  convert! h using 1
  unfold own Line.turn; ring

theorem doff (j : Line) {r : ℝ} (u v : ℝ) (hr : 0 < r) (hv : 0 < v) :
    HasDerivAt (fun t => j.term u t v) (-off j r u v) r := by
  have p := hasDerivAt_id' r
  have h := (((((deriv_sq r).const_sub (u^2)).sub_const (v^2)).const_mul (j.turn u)).div
    ((p.const_mul 2).mul_const v) (by positivity)).const_add (j.phi u)
  convert! h using 1
  unfold off
  field_simp
  ring

theorem dα (i j k : Line) {r u v : ℝ} (q : ℝ)
    (hr : 0 < r) (hx : (dot r)^2 < 1) (hy : (dot u)^2 < 1) (hz : (dot v)^2 < 1) (hd : 0 < det r u v) :
    HasDerivAt (fun t => (q+i.w)*α t u v + (q+j.w)*α u t v + (q+k.w)*α v t u)
      (aw i j k q r u v / √(det r u v)) r := by
  have h : HasDerivAt dot (-r) r := by
    convert! (((deriv_sq r).div_const 2).const_sub 1) using 1
    ring
  have hj : 0 < Δ (dot u) (dot r) (dot v) := by
    rw [Δ_swap, Δ_rot]; exact hd
  have hk : 0 < Δ (dot v) (dot r) (dot u) := by rw [← Δ_rot]; exact hd
  have a := ((angle_own hy hz hd).comp r h).const_mul (q+i.w)
  have b := ((angle_off hx hz hj).comp r h).const_mul (q+j.w)
  have d := ((angle_off hx hy hk).comp r h).const_mul (q+k.w)
  rw [Δ_swap (dot u), Δ_rot] at b
  rw [← Δ_rot] at d
  convert! (a.add b).add d using 1
  have h0 : 0 < 4-r^2 := by unfold dot at hx; nlinarith
  have e : 1 - (dot r)^2 = r^2*(4-r^2)/4 := by unfold dot; ring
  unfold aw det
  rw [e]
  unfold det at hd
  field_simp
  unfold dot
  ring

theorem dvalue (i j k : Line) {r u v : ℝ} (q c m : ℝ)
    (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (hx : (dot r)^2 < 1) (hy : (dot u)^2 < 1) (hz : (dot v)^2 < 1) (hd : 0 < det r u v) :
    HasDerivAt (fun t => value i j k q c m t u v) (grad i j k q c m r u v) r := by
  have h := (((((dterm i r u v).add (doff j u v hr hv)).add (doff k v u hr hu)).add
    (dα i j k q hr hx hy hz hd)).sub ((dcap c r u v).const_mul m))
  convert! h using 1
  · funext t
    simp only [Pi.sub_apply,Pi.add_apply]
    have e : j.term u v t = j.term u t v := by unfold Line.term; ring
    have f : α u v t = α u t v := angle_swap _ _ _
    unfold value Line.side
    rw [e,f]; ring

end T31.Quad

-- The local theorem audit includes private lemmas.
