module
public import T31.NodeSide10
@[expose] public section
namespace T31.Node.Est
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def Err (u t h : ℝ) : Prop := |u-t| ≤ h
variable {u v t r e f a b c g h k : ℝ}
theorem Err.plus (p : Err u t e) (q : Err v r f) : Err (u+v) (t+r) (e+f) := by
  unfold Err
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add p q)
theorem Err.minus (p : Err u t e) (q : Err v r f) : Err (u-v) (t-r) (e+f) := by
  unfold Err
  rw [sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add p q)
theorem Err.times (p : Err u t e) (q : |v| ≤ f) : Err (v*u) (v*t) (f*e) := by
  unfold Err
  rw [← mul_sub,abs_mul]
  exact mul_le_mul q p (abs_nonneg _) ((abs_nonneg _).trans q)
theorem Err.budget (p : Err u t e) (q : e ≤ f) : Err u t f := le_trans p q
theorem Err.lo (p : Err u t e) : t-e ≤ u := by linarith only [(abs_le.mp p).1]
theorem Err.hi (p : Err u t e) : u ≤ t+e := by linarith only [(abs_le.mp p).2]
theorem Err.rewrite (p : Err u t e) (q : t = r) : Err u r e := q ▸ p

def dot2 (x y a b : ℝ) := x*a + y*b
def dot3 (m n x y a b c : ℝ) := m*x*a + (m*y+n*x)*b + n*y*c
def dot4 (m n x y a b c d : ℝ) :=
  m*(x*x)*a + (n*(x*x)+2*m*(x*y))*b + (m*(y*y)+2*n*(x*y))*c + n*(y*y)*d
def Q : ℝ := 2^60
def β : ℝ := 1099511627776 / scale
def unit (i : ℕ) := (i:ℝ)/scale
def bias (i : ℕ) := ((i:ℝ)-4503599627370496)/scale

variable {m n x y s z t w l j q p : ℝ}

theorem dot2_err (hx : |x| ≤ h) (hy : |y| ≤ h)
    (u : Err s (q*a) 1) (v : Err z (q*b) 1) :
    Err (dot2 x y s z) (q*dot2 x y a b) (2*h) := by
  exact (((u.times hx).plus (v.times hy)).budget (by linarith)).rewrite (by unfold dot2;ring)

theorem dot3_err (hm : |m| ≤ 2) (hn : |n| ≤ 2) (hx : |x| ≤ 14) (hy : |y| ≤ 14)
    (u : Err s (q*a^2) 1) (v : Err z (q*(a*b)) 1) (w : Err t (q*b^2) 1) :
    Err (dot3 m n x y s z t) (q*(dot2 m n a b * dot2 x y a b)) 112 := by
  have B {i j : ℝ} (p : |i| ≤ 2) (r : |j| ≤ 14) : |i*j| ≤ 2*14 := by
    rw [abs_mul]; exact mul_le_mul p r (abs_nonneg _) (by norm_num)
  have L := (abs_add_le ..).trans (add_le_add (B hm hy) (B hn hx))
  exact ((((u.times (B hm hx)).plus (v.times L)).plus (w.times (B hn hy))).budget
    (by norm_num)).rewrite (by unfold dot2;ring)

theorem dot4_err (hm : |m| ≤ 2) (hn : |n| ≤ 2) (hx : |x| ≤ 14) (hy : |y| ≤ 14)
    (u : Err s (q*a^3) 1) (v : Err z (q*(a^2*b)) 1) (w : Err t (q*(a*b^2)) 1)
    (z4 : Err j (q*b^3) 1) :
    Err (dot4 m n x y s z t j) (q*(dot2 m n a b * (dot2 x y a b)^2)) 3136 := by
  have B {i j : ℝ} (p : |i| ≤ 14) (r : |j| ≤ 14) : |i*j| ≤ 14*14 := by
    rw [abs_mul]; exact mul_le_mul p r (abs_nonneg _) (by norm_num)
  have C {i j : ℝ} (p : |i| ≤ 2) (r : |j| ≤ 14*14) : |i*j| ≤ 2*(14*14) := by
    rw [abs_mul]; exact mul_le_mul p r (abs_nonneg _) (by norm_num)
  have D {i j : ℝ} (p : |i| ≤ 2) (r : |j| ≤ 14*14) : |2*i*j| ≤ 4*(14*14) := by
    rw [abs_mul,abs_mul]; exact mul_le_mul (by norm_num;linarith) r (abs_nonneg _) (by norm_num)
  have L := (abs_add_le ..).trans (add_le_add (C hn (B hx hx)) (D hm (B hx hy)))
  have R := (abs_add_le ..).trans (add_le_add (C hm (B hy hy)) (D hn (B hx hy)))
  exact (((((u.times (C hm (B hx hx))).plus (v.times L)).plus (w.times R)).plus
    (z4.times (C hn (B hy hy)))).budget (by norm_num)).rewrite (by unfold dot2;ring)

structure Coeff (d : Knot) : Prop where
  m0 : |unit d.m0| ≤ 2
  m1 : |unit d.m1| ≤ 2
  x0 : |unit d.x0| ≤ 14
  x1 : |unit d.x1| ≤ 14
  y0 : |unit d.y0| ≤ 14
  y1 : |unit d.y1| ≤ 14
  z0 : |unit d.z0| ≤ 14
  z1 : |unit d.z1| ≤ 14
  A0 : |unit d.A0| ≤ 20
  A1 : |unit d.A1| ≤ 20
  w0 : |unit d.w0| ≤ 4
  w1 : |unit d.w1| ≤ 4
  B0 : |bias d.B0| ≤ 1000
  B1 : |bias d.B1| ≤ 1000

structure Axis (u : Uni) (a b x κ : ℝ) : Prop where
  active : u.on = 1
  a0 : Err u.a0 (Q*a) 1
  a1 : Err u.a1 (Q*b) 1
  v0 : (u.v0:ℝ) ≤ Q*(x^2-κ)*a
  v1 : (u.v1:ℝ) ≤ Q*(x^2-κ)*b
structure Square (u : Uni) (a b : ℝ) : Prop where
  b0 : Err u.b0 (Q*a^2) 1
  b1 : Err u.b1 (Q*(a*b)) 1
  b2 : Err u.b2 (Q*b^2) 1
  c0 : Err u.c0 (Q*a^3) 1
  c1 : Err u.c1 (Q*(a^2*b)) 1
  c2 : Err u.c2 (Q*(a*b^2)) 1
  c3 : Err u.c3 (Q*b^3) 1
structure Quot (a b q lo hi l c r : ℝ) : Prop where
  fst : Err lo (q*a) 1
  snd : Err hi (q*b) 1
  lhs : Err l (q*a^2) 1
  ctr : Err c (q*(a*b)) 1
  rhs : Err r (q*b^2) 1
structure Detail (u : Uni) (a b x : ℝ) : Prop extends Square u a b where
  q : Quot a b (Q/Real.sqrt (4-x^2)) u.q0 u.q1 u.Q0 u.Q1 u.Q2
  r : Quot a b (Q/x) u.r0 u.r1 u.R0 u.R1 u.R2
  s : Quot a b (Q/(x*Real.sqrt (4-x^2))) u.s0 u.s1 u.S0 u.S1 u.S2
end
end T31.Node.Est
