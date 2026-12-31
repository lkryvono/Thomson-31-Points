module
public import T31.NodeError10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {a b x y m n q κ r z i j k l : ℝ} {d : Knot} {u : Uni}

def cross (m n x y i j k l z : ℝ) :=
  dot3 m n x y k l z - β * dot2 m n i j

theorem cross_err (hm : |m| ≤ 2) (hn : |n| ≤ 2) (hx : |x| ≤ 14) (hy : |y| ≤ 14)
    (rr : Quot a b q i j k l z) :
    Err (cross m n x y i j k l z) (q * dot2 m n a b * (dot2 x y a b-β)) 156 := by
  have E := dot3_err hm hn hx hy rr.lhs rr.ctr rr.rhs
  have F := (dot2_err hm hn rr.fst rr.snd).times (show |β| ≤ 11 by norm_num [β,scale])
  exact ((E.minus F).budget (by norm_num)).rewrite (by ring)

def limb (m n x y : ℝ) (u : Uni) :=
  β * dot3 m n x y u.b0 u.b1 u.b2 - (1/2)*dot4 m n x y u.c0 u.c1 u.c2 u.c3
theorem limb_err (hm : |m| ≤ 2) (hn : |n| ≤ 2) (hx : |x| ≤ 14) (hy : |y| ≤ 14)
    (rr : Square u a b) :
    Err (limb m n x y u) (Q * dot2 m n a b * (β*dot2 x y a b-(dot2 x y a b)^2/2)) 2800 := by
  have E := (dot3_err hm hn hx hy rr.b0 rr.b1 rr.b2).times (show |β| ≤ 11 by norm_num [β,scale])
  have F := (dot4_err hm hn hx hy rr.c0 rr.c1 rr.c2 rr.c3).times (show |(1/2:ℝ)| ≤ 1/2 by norm_num)
  exact ((E.minus F).budget (by norm_num)).rewrite (by ring)

def blend (i j : ℕ) (a b : ℝ) := dot2 (unit i) (unit j) a b
def charge (d : Knot) (u : Uni) :=
  (1/2)*blend d.A0 d.A1 u.a0 u.a1 -
    ((4+3*β^2)/2)*blend d.m0 d.m1 u.a0 u.a1 +
    limb (unit d.m0) (unit d.m1) (unit d.x0) (unit d.x1) u +
    limb (unit d.m0) (unit d.m1) (unit d.y0) (unit d.y1) u +
    limb (unit d.m0) (unit d.m1) (unit d.z0) (unit d.z1) u
def C (d : Knot) (a b : ℝ) :=
  (blend d.A0 d.A1 a b - blend d.m0 d.m1 a b * (4 + (blend d.x0 d.x1 a b-β)^2 +
    (blend d.y0 d.y1 a b-β)^2 + (blend d.z0 d.z1 a b-β)^2))/2
theorem charge_err (h : Coeff d) (v : Axis u a b x κ) (w : Square u a b) :
    Err (charge d u) (Q*C d a b) 9200 := by
  have A := (dot2_err h.A0 h.A1 v.a0 v.a1).times (show |(1/2:ℝ)| ≤ 1/2 by norm_num)
  have M := (dot2_err h.m0 h.m1 v.a0 v.a1).times
    (show |(4+3*β^2)/2| ≤ 184 by norm_num [β,scale])
  have X := limb_err h.m0 h.m1 h.x0 h.x1 w
  have Y := limb_err h.m0 h.m1 h.y0 h.y1 w
  have Z := limb_err h.m0 h.m1 h.z0 h.z1 w
  exact (((((A.minus M).plus X).plus Y).plus Z).budget (by norm_num)).rewrite
    (by unfold C blend; ring)

def Xv (d : Knot) (u : Uni) :=
  2*cross (unit d.m0) (unit d.m1) (unit d.x0) (unit d.x1) u.q0 u.q1 u.Q0 u.Q1 u.Q2
def Yv (d : Knot) (u : Uni) :=
  2*cross (unit d.m0) (unit d.m1) (unit d.y0) (unit d.y1) u.r0 u.r1 u.R0 u.R1 u.R2
def Zv (d : Knot) (u : Uni) :=
  4*cross (unit d.m0) (unit d.m1) (unit d.z0) (unit d.z1) u.s0 u.s1 u.S0 u.S1 u.S2
def X (d : Knot) (a b x : ℝ) :=
  2*blend d.m0 d.m1 a b * (blend d.x0 d.x1 a b-β)/Real.sqrt (4-x^2)
def Y (d : Knot) (a b x : ℝ) :=
  2*blend d.m0 d.m1 a b * (blend d.y0 d.y1 a b-β)/x
def Z (d : Knot) (a b x : ℝ) :=
  4*blend d.m0 d.m1 a b * (blend d.z0 d.z1 a b-β)/(x*Real.sqrt (4-x^2))

theorem x_err (h : Coeff d) (v : Detail u a b x) : Err (Xv d u) (Q*X d a b x) 312 := by
  have H := (cross_err h.m0 h.m1 h.x0 h.x1 v.q).times (show |(2:ℝ)| ≤ 2 by norm_num)
  exact (H.budget (by norm_num)).rewrite (by unfold X blend; simp only [div_eq_mul_inv]; ring)
theorem y_err (h : Coeff d) (v : Detail u a b x) : Err (Yv d u) (Q*Y d a b x) 312 := by
  have H := (cross_err h.m0 h.m1 h.y0 h.y1 v.r).times (show |(2:ℝ)| ≤ 2 by norm_num)
  exact (H.budget (by norm_num)).rewrite (by unfold Y blend; simp only [div_eq_mul_inv]; ring)
theorem z_err (h : Coeff d) (v : Detail u a b x) : Err (Zv d u) (Q*Z d a b x) 624 := by
  have H := (cross_err h.m0 h.m1 h.z0 h.z1 v.s).times (show |(4:ℝ)| ≤ 4 by norm_num)
  exact (H.budget (by norm_num)).rewrite (by unfold Z blend; simp only [div_eq_mul_inv]; ring)

def W (d : Knot) (a b : ℝ) := blend d.w0 d.w1 a b
def B (d : Knot) (a b : ℝ) := dot2 (bias d.B0) (bias d.B1) a b
theorem w_err (h : Coeff d) (v : Axis u a b x κ) : Err (W d u.a0 u.a1) (Q*W d a b) 8 := by
  exact (dot2_err h.w0 h.w1 v.a0 v.a1).budget (by norm_num)
theorem b_err (h : Coeff d) (v : Axis u a b x κ) : Err (B d u.a0 u.a1) (Q*B d a b) 2000 := by
  exact (dot2_err h.B0 h.B1 v.a0 v.a1).budget (by norm_num)
theorem r_upper (d : Knot) (v : Axis u a b x κ) :
    W d u.v0 u.v1 ≤ Q*(W d a b*(x^2-κ)) := by
  have p (j : ℕ) : 0 ≤ unit j := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  exact (add_le_add (mul_le_mul_of_nonneg_left v.v0 (p d.w0))
    (mul_le_mul_of_nonneg_left v.v1 (p d.w1))).trans_eq (by unfold W blend dot2; ring)
end
end T31.Node.Est
