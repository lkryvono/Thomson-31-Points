module
public import T31.RawGeo

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
variable {r u v F W : ℝ} {k : ℕ} {f : Row}
def ang (x y z : ℕ) (u v r : ℝ) :=
  (angleJ (measuredP x) (measuredP y) (measuredP z) u v).dd r

theorem Angles.pay (A : Angles f k r u v W) (T : Triangle r u v) (m x y z : ℕ) :
    AtFee (anglesK 1 f m x y z k) 1 (W*(detR r u v*ang x y z u v r)) := by
  have H := ((((IsCost.pos A.sum m).add (A.own.prod x m)).add (A.oth.prod y m)).add (A.end0.prod z m)).done
  apply AtFee.mono H
  unfold ang
  rw [angle_dd _ _ _ (measuredP m) T]
  exact le_of_eq (by ring)
theorem Envelope.angle (P : Envelope f r u v F) (T : Triangle r u v) (m x y z : ℕ) :
    AtFee (max (anglesK 1 f m x y z 13) (anglesK 1 f m x y z 20)) 1
     (F*ang x y z u v r) := by
  apply at_two (P.a0.pay T m x y z) (P.a1.pay T m x y z)
  have D : detR r u v ≠ 0 := (Real.sqrt_pos.mpr T.det).ne'
  have e : F*ang x y z u v r = F/detR r u v * (detR r u v*ang x y z u v r) := by
    field_simp [D]
  rw [e]
  exact (linear P.li P.hi _).symm

end
end T31.One.Lane.Fix
