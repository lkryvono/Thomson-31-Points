module
public import T31.LaneSupport

@[expose] public section
namespace T31.One.Lane
open Face CaseGeometry
noncomputable section
set_option maxHeartbeats 600000

def cosE (r u v : ℝ) := (u^2+v^2-r^2)/(u*v)

def cosOwn (u v : ℝ) : Jet :=
  ⟨fun r => cosE r u v,fun r => -2*r/(u*v),fun _ => -2/(u*v)⟩
def cosOff (r v : ℝ) : Jet :=
  ⟨fun u => cosE r u v,fun u => 1/v - (v^2-r^2)/(u^2*v),fun u => 2*(v^2-r^2)/(u^3*v)⟩

theorem cosOwn_at (r u v : ℝ) : (cosOwn u v).At r := by
  constructor
  · exact (((deriv_sq r).const_sub (u^2+v^2)).div_const (u*v)).congr_deriv
      (by dsimp [cosOwn]; ring)
  · exact (((hasDerivAt_id' r).const_mul (-2)).div_const (u*v)).congr_deriv
      (by dsimp [cosOwn]; ring)

theorem cosOff_at {u v : ℝ} (r : ℝ) (hu : 0 < u) (hv : 0 < v) : (cosOff r v).At u := by
  constructor
  · apply ((((deriv_sq u).add_const (v^2)).sub_const (r^2)).div
      ((hasDerivAt_id' u).mul_const v) (mul_pos hu hv).ne').congr_deriv
    dsimp [cosOff]; field_simp; ring
  · apply ((((hasDerivAt_const u (v^2-r^2)).div ((deriv_sq u).mul_const v)
      (by positivity)).const_sub (1/v))).congr_deriv
    dsimp [cosOff]; field_simp; ring

theorem cosE_swap (r u v : ℝ) : cosE r u v = cosE r v u := by
  unfold cosE
  rw [add_comm,mul_comm]

theorem corner_eq (Y : Config) (i j k : Label) :
    T31.corner Y i j k = cosE (chord Y i j) (chord Y j k) (chord Y k i) := by
  rw [Labels.rev Y k i,cosE_swap];rfl

def angOwn (u v : ℝ) := (Jet.own (Jet.dot.v u) (Jet.dot.v v)).comp Jet.dot
def angOff (r v : ℝ) := (Jet.off (Jet.dot.v r) (Jet.dot.v v)).comp Jet.dot

theorem angOwn_at {r u v : ℝ} (x : (Jet.dot.v u)^2 < 1) (y : (Jet.dot.v v)^2 < 1)
    (d : 0 < gram r u v) : (angOwn u v).At r :=
  (Jet.own_at x y d).comp (Jet.dot_at _)
theorem angOff_at {r u v : ℝ} (x : (Jet.dot.v u)^2 < 1) (y : (Jet.dot.v v)^2 < 1)
    (d : 0 < gram r u v) : (angOff r v).At u :=
  (Jet.off_at x y d).comp (Jet.dot_at _)

def halfGrad (r u v : ℝ) := (Jet.dot.v r - Jet.dot.v u * Jet.dot.v v)*r
def halfCurve (r u v : ℝ) := Jet.dot.v r - Jet.dot.v u * Jet.dot.v v - r^2

theorem gram_d (r u v : ℝ) :
    HasDerivAt (fun t => gram t u v) (2 * halfGrad r u v) r := by
  apply ((hasDerivAt_Δ (Jet.dot.v r) (Jet.dot.v u) (Jet.dot.v v)).comp r (Jet.dot_at r).1).congr_deriv
  dsimp [halfGrad,Jet.dot];ring

theorem grad_d (r u v : ℝ) :
    HasDerivAt (fun t => halfGrad t u v) (halfCurve r u v) r := by
  apply ((((Jet.dot_at r).1.sub_const (Jet.dot.v u * Jet.dot.v v)).mul (hasDerivAt_id' r))).congr_deriv
  dsimp [halfCurve,Jet.dot];ring

def detJet (u v : ℝ) : Jet :=
  ⟨fun r => detR r u v,fun r => halfGrad r u v/detR r u v,
    fun r => halfCurve r u v/detR r u v - (halfGrad r u v)^2/(detR r u v)^3⟩

theorem detJet_at {r u v : ℝ} (d : 0 < gram r u v) : (detJet u v).At r := by
  have pos : 0 < detR r u v := Real.sqrt_pos.mpr d
  have h : HasDerivAt (fun t => detR t u v) (halfGrad r u v/detR r u v) r := by
    apply ((gram_d r u v).sqrt d.ne').congr_deriv
    unfold detR
    ring
  refine ⟨h,?_⟩
  apply ((grad_d r u v).div h pos.ne').congr_deriv
  dsimp [detJet]
  field_simp
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
