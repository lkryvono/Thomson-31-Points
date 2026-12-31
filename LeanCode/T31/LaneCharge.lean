module
public import T31.LaneBill

@[expose] public section

/-! Exact decomposition behind the four terms in the axis charge.
 The moving side's determinant coefficient is differentiated twice.
 The cross side coefficients remain fixed at each evaluation. -/
namespace T31.One.Lane.Form
open T31.Face
noncomputable section
set_option maxHeartbeats 850000

def ownCharge (a : Fees Jet) (r u v : ℝ) :=
  a.offset.dd r - a.halfW.dd r * cosE r u v + 4*a.halfW.d r*r/(u*v) +
  2*a.halfW.v r/(u*v) + a.u.dd r*Jet.dot.v u + a.v.dd r*Jet.dot.v v +
  a.z.dd r*detR r u v + 2*a.z.d r*(detJet u v).d r
def otherCharge (b c : Fees ℝ) (r u v : ℝ) :=
  2*b.halfW*(u^2-v^2)/(r^3*v) + 2*c.halfW*(v^2-u^2)/(r^3*u)
def heightCharge (a : Fees Jet) (b c : Fees ℝ) (r u v : ℝ) :=
  (a.z.v r+b.z+c.z)*(detJet u v).dd r - b.v - c.u

theorem combined_dd (a : Fees Jet) (b c : Fees ℝ) (i j k : ℕ) (r u v : ℝ) :
    (combined a b c i j k u v).dd r =
      ownCharge a r u v + otherCharge b c r u v +
      (angleJ (measuredP i) (measuredP j) (measuredP k) u v).dd r +
      heightCharge a b c r u v := by
  dsimp only [combined,mainJ,sideJ,Jet.add,Jet.mul,Jet.constant,Jet.scale,ownCharge,
    otherCharge,heightCharge,cosOwn,cosOff]
  rw [show (detJet u v).v r = detR r u v from rfl,show Jet.dot.dd r = -1 from rfl]
  ring

theorem angle_dd (x y z m : ℝ) {r u v : ℝ} (t : Triangle r u v) :
    let a := Jet.dot.v u
    let b := Jet.dot.v v
    let g := gram r u v
    detR r u v * (angleJ x y z u v).dd r =
      m*qSum r a b g + (x-m)*qOwn r a b g +
        (y-m)*qOther r a b g + (z-m)*qOther r b a g := by
  have g : gram r v u = gram r u v := by unfold gram Δ; ring
  have p := qOther_id (u:=v) (v:=u) t.start t.stop (g.symm ▸ t.det)
  rw [show detR r v u = detR r u v by unfold detR;rw [g],g] at p
  dsimp only [angleJ,Jet.add,Jet.scale]
  rw [← qSum_id t.start t.stop _ _ _ t.det,← qOwn_id t.det,
    ← qOther_id t.start t.stop t.det,← p]
  ring

def changeRate (p q : Fees Jet) (r u v : ℝ) :=
  (q.offset.d r-p.offset.d r) - (q.halfW.d r-p.halfW.d r)*cosE r u v +
  (q.u.d r-p.u.d r)*Jet.dot.v u + (q.v.d r-p.v.d r)*Jet.dot.v v +
  (q.z.d r-p.z.d r)*detR r u v

theorem combined_jump (p q : Fees Jet) (b c : Fees ℝ) (i j k : ℕ) (r u v : ℝ)
    (agree : sample p r = sample q r) :
    (combined q b c i j k u v).d r - (combined p b c i j k u v).d r =
      changeRate p q r u v := by
  have w : p.halfW.v r = q.halfW.v r := congrArg Fees.halfW agree
  have z : p.z.v r = q.z.v r := congrArg Fees.z agree
  dsimp only [combined,mainJ,Jet.add,Jet.mul,Jet.scale,changeRate]
  rw [w,z,show (detJet u v).v r = detR r u v from rfl,
    show (cosOwn u v).v r = cosE r u v from rfl]
  ring

theorem agrees (p q : Fees Jet) (b c : Fees ℝ) (i j k : ℕ) (r u v : ℝ)
    (agree : sample p r = sample q r) :
    (combined q b c i j k u v).v r = (combined p b c i j k u v).v r := by
  rw [combined_value,combined_value,agree]
end
end T31.One.Lane.Form

-- The local theorem audit includes private lemmas.
