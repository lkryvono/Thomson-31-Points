module
public import T31.NodeTwin10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul

structure Scores10 where
  (Sp Sn B Boff Xp Xn Yp Yn Zp Zn w r : ℕ)

namespace Scores10
variable (c : Scores10)
def S (a b z : ℕ) := ((c.Sp:ℝ)+a-c.Sn-b-z)/(2*scale^3*2^60)
def U (a b : ℕ) := ((c.Xp:ℝ)+a+kU-c.Xn-b)/(scale^2*2^60)
def Z (a b : ℕ) := ((a:ℝ)+kZ-b)/(scale^2*2^60)
def W := ((c.w:ℝ)+kW)/(scale*2^60)
def R := ((c.r:ℝ)+kR)/(scale*2^60)

variable {c} {x o y a b z f : ℕ}
theorem s_pay (one : o = 1)
    (h : x *' kv +' (c.Sn +' f *' o) +' b +' z *' o ≤ c.Sp +' a) :
    fp56 x + f/(2*scale^3*2^60) ≤ c.S a b z := by
  change x * kv + (c.Sn + f * o) + b + z * o ≤ c.Sp + a at h
  rw [one,mul_one,mul_one] at h
  have g := Nat.cast_le (α:=ℝ) |>.mpr h
  norm_num [fp56,S,scale,kv] at g ⊢
  linarith only [g]
theorem u_pay (one : o = 1)
    (h : x *' ku +' c.Xn +' b +' f *' o ≤ c.Xp +' a +' kU *' o) :
    fp28 x + f/(scale^2*2^60) ≤ c.U a b := by
  change x * ku + c.Xn + b + f * o ≤ c.Xp + a + kU * o at h
  rw [one,mul_one,mul_one] at h
  have g := Nat.cast_le (α:=ℝ) |>.mpr h
  norm_num [fp28,U,scale,ku,kU] at g ⊢
  linarith only [g]
theorem z_pay (one : o = 1)
    (h : x *' ku +' b +' f *' o ≤ a +' kZ *' o) :
    fp28 x + f/(scale^2*2^60) ≤ Z a b := by
  change x * ku + b + f * o ≤ a + kZ * o at h
  rw [one,mul_one,mul_one] at h
  have g := Nat.cast_le (α:=ℝ) |>.mpr h
  norm_num [fp28,Z,scale,ku,kZ] at g ⊢
  linarith only [g]
theorem w_pay (one : o = 1) (h : c.w +' kW *' o ≤ x *' kw) :
    c.W ≤ fp28 x := by
  change c.w + kW * o ≤ x * kw at h
  rw [one,mul_one] at h
  have g := Nat.cast_le (α:=ℝ) |>.mpr h
  norm_num [fp28,W,scale,kw,kW] at g ⊢
  linarith only [g]
theorem r_pay (one : o = 1) (h : x *' kw +' f *' o ≤ c.r +' kR *' o) :
    fp28 x + f/(scale*2^60) ≤ c.R := by
  change x * kw + f * o ≤ c.r + kR * o at h
  rw [one,mul_one,mul_one] at h
  have g := Nat.cast_le (α:=ℝ) |>.mpr h
  norm_num [fp28,R,scale,kw,kR] at g ⊢
  linarith only [g]
end Scores10

structure ApproxBare10 (c : Scores10) (p : Pol) (σ τ κ x : ℝ) (a b : Fees ℝ) : Prop where
  sp : c.S c.B c.Boff p.sigP ≤ sideS σ a
  sm : c.S c.Boff c.B p.sigM ≤ sideS τ b
  w : 2*a.halfW ≤ c.W
  r : c.R ≤ sideR κ a x
  same : b.halfW = a.halfW

structure Approx10 (c : Scores10) (p : Pol) (σ τ κ x : ℝ) (a b : Fees ℝ) : Prop
    extends ApproxBare10 c p σ τ κ x a b where
  P : c.U c.Yp c.Yn ≤ a.v + 2
  Q : c.U c.Yn c.Yp ≤ a.u + 2
  rp : Scores10.Z c.Zp c.Zn ≤ a.z + 1
  rm : Scores10.Z c.Zn c.Zp ≤ b.z + 1
  u : b.u = a.v
  v : b.v = a.u

end
end T31.Node
