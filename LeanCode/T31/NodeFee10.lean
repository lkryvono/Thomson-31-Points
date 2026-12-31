module
public import T31.NodeK9
public import T31.NodeScalar10
public import T31.Certificates.Node.Node10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def eWord (d : Data) (k l : ℕ) := (ticks d k + 512)^2 * 2^(58-2*l)
def fs10 (w e : ℕ) : ℝ :=
  (Node10.feeS (Node10.lane w 1 + Node10.lane w 5 - Node10.jU) e : ℝ) / (2 * scale^3 * 2^60)
def fu10 (w n e : ℕ) : ℝ :=
  (Node10.feeU (Node10.lane w n) e : ℝ) / (scale^2 * 2^60)
def fw10 (w e : ℕ) : ℝ :=
  (Node10.feeW (Node10.lane w 0) e : ℝ) / (scale * 2^60)

theorem lane_eq10 (w n : ℕ) : Cert.lane w n = Node10.lane w n := by
  change (w >>> (64*n)) &&& (2^64-1) = (w >>> (64*n)) % (2^64)
  rw [Nat.and_two_pow_sub_one_eq_mod]

variable {d : Data} {k l : ℕ} {X : Segment}

theorem eWord_scale (h : l ≤ 9) :
    (eWord d k l:ℝ) = (pitch d k l)^2 * scale^2 * 2^58 := by
  have p : (2:ℝ)^(58-2*l) * ((2:ℝ)^l)^2 = 2^58 := by
    rw [← pow_mul, ← pow_add,show 58 - 2*l + l*2 = 58 by omega]
  unfold eWord pitch
  push_cast
  have hS := scale_pos
  rw [← p]
  field_simp <;> ring

theorem fee_raw (h : l ≤ 9) (size : X.hi-X.lo ≤ pitch d k l) (v : X.Valid)
    (n : ℕ) :
    X.fee (rdS n) ≤ (Node10.feeS n (eWord d k l) : ℝ) / (2 * scale^3 * 2^60) := by
  have hS := scale_pos
  have h1 : (n : ℝ) - Cert.U ≤ ((n-Node10.jU:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    change (n:ℝ) ≤ ((n-Cert.U:ℕ):ℝ) + Cert.U
    exact_mod_cast (show n ≤ n - Cert.U + Cert.U by omega)
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr v.2.1.le) size 2
  change ((n:ℝ)-Cert.U)/scale * (X.hi-X.lo)^2 / 8 ≤
    (((n - Node10.jU) * eWord d k l : ℕ):ℝ) / _
  rw [Nat.cast_mul,eWord_scale h]
  refine le_trans (b := ((n-Node10.jU:ℕ):ℝ)/scale * (pitch d k l)^2 / 8) ?_ ?_
  · exact div_le_div_of_nonneg_right
      (mul_le_mul (div_le_div_of_nonneg_right h1 hS.le) h2 (sq_nonneg _) (div_nonneg (Nat.cast_nonneg _) hS.le)) (by norm_num)
  have ident : ∀ z t : ℝ, z/scale*t^2/8 = z*(t^2*scale^2*2^58)/(2*scale^3*2^60) := by
    intro z t
    field_simp <;> ring
  exact le_of_eq (ident _ _)

theorem ceil10 (m n : ℕ) (h : 0 < n) :
    (m:ℝ) ≤ (((m/n+1 : ℕ):ℝ) * n) := by
  exact_mod_cast (Nat.div_lt_iff_lt_mul h |>.mp (show m/n < m/n+1 by omega)).le

theorem fee_s10 (h : l ≤ 9) (size : X.hi-X.lo ≤ pitch d k l) (v : X.Valid)
    (w : ℕ) : X.fee (lc w 1 + lc w 5) ≤ fs10 w (eWord d k l) := by
  apply le_trans _ (fee_raw h size v (Node10.lane w 1 + Node10.lane w 5 - Node10.jU))
  unfold Segment.fee
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold lc rdS
  rw [lane_eq10,lane_eq10,← add_div]
  apply div_le_div_of_nonneg_right _ scale_pos.le
  have a : Node10.lane w 1 + Node10.lane w 5 ≤
      Node10.lane w 1 + Node10.lane w 5 - Node10.jU + Cert.U := by
    change Node10.lane w 1 + Node10.lane w 5 ≤
      Node10.lane w 1 + Node10.lane w 5 - Cert.U + Cert.U
    omega
  have b := Nat.cast_le (α:=ℝ) |>.mpr a
  push_cast only [Nat.cast_add] at b
  linarith only [b]

theorem fee_u10 (h : l ≤ 9) (size : X.hi-X.lo ≤ pitch d k l) (v : X.Valid)
    (w n : ℕ) : X.fee (lc w n) ≤ fu10 w n (eWord d k l) := by
  rw [lc,lane_eq10]
  refine (fee_raw h size v _).trans ?_
  let y := Node10.feeS (Node10.lane w n) (eWord d k l)
  have u := ceil10 y 200000000000 (by decide)
  change (y:ℝ)/(2*scale^3*2^60) ≤ ((y/200000000000+1:ℕ):ℝ) / (scale^2*2^60)
  norm_num [scale] at u ⊢
  linarith only [u]

theorem fee_w10 (h : l ≤ 9) (size : X.hi-X.lo ≤ pitch d k l) (v : X.Valid)
    (w : ℕ) : X.fee (2*lc w 0) ≤ fw10 w (eWord d k l) := by
  rw [lc,lane_eq10]
  rw [show ∀ x, X.fee (2*x) = 2*X.fee x by intro x; unfold Segment.fee; ring]
  refine le_trans (mul_le_mul_of_nonneg_left (fee_raw h size v _) (by norm_num : (0:ℝ) ≤ 2)) ?_
  let y := Node10.feeS (Node10.lane w 0) (eWord d k l)
  have u := ceil10 y 10000000000000000000000 (by decide)
  change 2*((y:ℝ)/(2*scale^3*2^60)) ≤ ((y/10000000000000000000000+1:ℕ):ℝ) / (scale*2^60)
  norm_num [scale] at u ⊢
  linarith only [u]
end
end T31.Node
