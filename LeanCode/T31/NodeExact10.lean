module
public import T31.NodeApprox10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {u : Uni} (d : Knot) (p : Pol) (tl : ℕ)

def leg (p : Pol) (tl : ℕ) (u : Uni) : ℝ :=
  u.hr + unit p.sum * Q - (unit p.M1*u.p1 + unit p.M2*u.p2 + unit p.M3*u.p3 +
    unit p.M4*u.p4 + unit p.M5*u.p5 + unit p.M6*u.p6 + unit p.M7*u.p7 + unit tl)
def shift (i : ℕ) : ℝ := (i:ℝ)/(2*scale^3) - 128*Q

private theorem nadd (x y : ℕ) : Nat.add x y = x+y := rfl
private theorem nmul (x y : ℕ) : Nat.mul x y = x*y := rfl

theorem sp_eqA (ho : u.on = 1) :
    Q*(score10A u tl d p).S (score10A u tl d p).B (score10A u tl d p).Boff p.sigP =
    leg p tl u + W d u.a0 u.a1 + B d u.a0 u.a1 + 2*Q - shift p.sigP := by
  simp only [score10A,Scores10.S,nadd,nmul,ho]
  norm_num [Q,unit,scale,leg,W,blend,B,dot2,bias,shift,K22,kr,kM,kS,kB]
  ring

theorem sm_eqA (ho : u.on = 1) :
    Q*(score10A u tl d p).S (score10A u tl d p).Boff (score10A u tl d p).B p.sigM =
    leg p tl u + W d u.a0 u.a1 - B d u.a0 u.a1 + 2*Q - shift p.sigM := by
  simp only [score10A,Scores10.S,nadd,nmul,ho]
  norm_num [Q,unit,scale,leg,W,blend,B,dot2,bias,shift,K22,kr,kM,kS,kB]
  ring

theorem w_eqA  :
    Q*(score10A u tl d p).W =
    W d u.a0 u.a1 + (1099511627776:ℝ)/scale := by
  simp only [score10A,Scores10.W,nadd,nmul]
  norm_num [Q,unit,scale,W,blend,dot2,kW]
  ring

theorem r_eqA  :
    Q*(score10A u tl d p).R =
    W d u.v0 u.v1 + Q/16 := by
  simp only [score10A,Scores10.R,nadd,nmul]
  norm_num [Q,unit,scale,W,blend,dot2,kR]
  ring

theorem sp_eq (ho : u.on = 1) :
    Q*(score10 u tl d p).S (score10 u tl d p).B (score10 u tl d p).Boff p.sigP =
    leg p tl u + W d u.a0 u.a1 + B d u.a0 u.a1 + charge d u + 2*Q - shift p.sigP := by
  simp only [score10,Scores10.S,nadd,nmul,ho]
  norm_num [Q,unit,scale,leg,W,blend,B,dot2,bias,shift,K22,kr,kM,kS,kB,K1,bO,km,charge,limb,β,dot3,dot4]
  ring

theorem sm_eq (ho : u.on = 1) :
    Q*(score10 u tl d p).S (score10 u tl d p).Boff (score10 u tl d p).B p.sigM =
    leg p tl u + W d u.a0 u.a1 - B d u.a0 u.a1 + charge d u + 2*Q - shift p.sigM := by
  simp only [score10,Scores10.S,nadd,nmul,ho]
  norm_num [Q,unit,scale,leg,W,blend,B,dot2,bias,shift,K22,kr,kM,kS,kB,K1,bO,km,charge,limb,β,dot3,dot4]
  ring

theorem w_eq  :
    Q*(score10 u tl d p).W =
    W d u.a0 u.a1 + (1099511627776:ℝ)/scale := by
  simp only [score10,Scores10.W,nadd,nmul]
  norm_num [Q,unit,scale,W,blend,dot2,kW]
  ring

theorem r_eq  :
    Q*(score10 u tl d p).R =
    W d u.v0 u.v1 + Q/16 := by
  simp only [score10,Scores10.R,nadd,nmul]
  norm_num [Q,unit,scale,W,blend,dot2,kR]
  ring

theorem p_eq  :
    Q*(score10 u tl d p).U (score10 u tl d p).Yp (score10 u tl d p).Yn =
    Xv d u + Yv d u + 2*Q - 32768 := by
  simp only [score10,Scores10.U,nadd,nmul]
  norm_num [Q,unit,scale,Xv,Yv,cross,β,dot2,dot3,bO,kU]
  ring

theorem q_eq  :
    Q*(score10 u tl d p).U (score10 u tl d p).Yn (score10 u tl d p).Yp =
    Xv d u - Yv d u + 2*Q - 32768 := by
  simp only [score10,Scores10.U,nadd,nmul]
  norm_num [Q,unit,scale,Xv,Yv,cross,β,dot2,dot3,bO,kU]
  ring

theorem zp_eq  :
    Q*Scores10.Z (score10 u tl d p).Zp (score10 u tl d p).Zn =
    Zv d u + Q - 32768 := by
  simp only [score10,Scores10.Z,nadd,nmul]
  norm_num [Q,unit,scale,Zv,cross,β,dot2,dot3,bO,kZ]
  ring

theorem zm_eq  :
    Q*Scores10.Z (score10 u tl d p).Zn (score10 u tl d p).Zp =
    -Zv d u + Q - 32768 := by
  simp only [score10,Scores10.Z,nadd,nmul]
  norm_num [Q,unit,scale,Zv,cross,β,dot2,dot3,bO,kZ]
  ring
end
end T31.Node.Est
