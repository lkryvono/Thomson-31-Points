module
public import T31.NodeExact10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {a b x κ H σ τ : ℝ} {d : Knot} {u : Uni} {p : Pol} {tl : ℕ}

def dirPos (d : Knot) (H a b x : ℝ) : Fees ℝ :=
  ⟨H+B d a b+C d a b, W d a b/2,X d a b x - Y d a b x,X d a b x + Y d a b x,Z d a b x⟩
def dirNeg (d : Knot) (H a b x : ℝ) : Fees ℝ :=
  ⟨H-B d a b+C d a b, W d a b/2,X d a b x + Y d a b x,X d a b x - Y d a b x,-Z d a b x⟩
def dirPosA (d : Knot) (H a b _ : ℝ) : Fees ℝ :=
  ⟨H+B d a b,W d a b/2,0,0,0⟩
def dirNegA (d : Knot) (H a b _ : ℝ) : Fees ℝ :=
  ⟨H-B d a b,W d a b/2,0,0,0⟩

structure Shifts (p : Pol) (σ τ : ℝ) : Prop where
  pos : Q*σ + 16384 ≤ shift p.sigP
  neg : Q*τ + 16384 ≤ shift p.sigM

theorem Qpos : 0 < Q := by norm_num [Q]
theorem Wpad : (8:ℝ) ≤ 1099511627776/scale := by norm_num [scale]

theorem fullA (w : Coeff d) (v : Axis u a b x κ) (sh : Shifts p σ τ)
    (j : leg p tl u ≤ Q*H + 1000) :
    ApproxBare10 (score10A u tl d p) p σ τ κ x (dirPosA d H a b x) (dirNegA d H a b x) := by
  have we := w_err w v
  have be := b_err w v
  constructor
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [sp_eqA d p tl v.active]
    dsimp only [sideS,dirPosA]
    linarith only [sh.pos,j,we.hi,be.hi]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [sm_eqA d p tl v.active]
    dsimp only [sideS,dirNegA]
    linarith only [sh.neg,j,we.hi,be.lo]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [w_eqA]
    dsimp only [dirPosA]
    linarith only [we.lo,Wpad]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [r_eqA]
    dsimp only [sideR,dirPosA]
    linarith only [r_upper d v]
  · rfl

theorem full (w : Coeff d) (v : Axis u a b x κ) (r : Detail u a b x) (sh : Shifts p σ τ)
    (j : leg p tl u ≤ Q*H + 1000) :
    Approx10 (score10 u tl d p) p σ τ κ x (dirPos d H a b x) (dirNeg d H a b x) := by
  have we := w_err w v
  have be := b_err w v
  refine ⟨⟨?_,?_,?_,?_,rfl⟩,?_,?_,?_,?_,rfl,rfl⟩
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [sp_eq d p tl v.active]
    dsimp only [sideS,dirPos]
    linarith only [sh.pos,j,we.hi,be.hi, (charge_err w v r.toSquare).hi]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [sm_eq d p tl v.active]
    dsimp only [sideS,dirNeg]
    linarith only [sh.neg,j,we.hi,be.lo, (charge_err w v r.toSquare).hi]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [w_eq]
    dsimp only [dirPos]
    linarith only [we.lo,Wpad]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [r_eq]
    dsimp only [sideR,dirPos]
    linarith only [r_upper d v]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [p_eq]
    dsimp only [dirPos]
    linarith only [(x_err w r).hi, (y_err w r).hi]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [q_eq]
    dsimp only [dirPos]
    linarith only [(x_err w r).hi, (y_err w r).lo]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [zp_eq]
    dsimp only [dirPos]
    linarith only [(z_err w r).hi]
  · apply (mul_le_mul_iff_right₀ Qpos).mp
    rw [zm_eq]
    dsimp only [dirNeg]
    linarith only [(z_err w r).lo]
end
end T31.Node.Est
