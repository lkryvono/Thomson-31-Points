module
public import T31.Sample13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CaseGeometry Face Rims Finset
noncomputable section

theorem error_of {x y k : ℕ} (a : 21*(mx x y-mn x y) ≤ 2*k)
    {D : ℝ} (h : |D| ≤ 31500000) :
    ((y:ℝ)-x)*D ≤ 3000000*k := by
  apply extrapolate h
  have t : mx x y - mn x y = x-y+(y-x) := by
    change x+(y-x)-(x-(x-y)) = _
    omega
  rw [t] at a
  have e : 21*((x-y:ℕ)+(y-x:ℕ):ℝ) ≤ 2*k := by exact_mod_cast a
  rcases le_total x y with q|q
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast q))]
    rw [Nat.sub_eq_zero_of_le q,Nat.cast_zero,Nat.cast_sub q] at e
    linarith only [e]
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast q))]
    rw [Nat.sub_eq_zero_of_le q,Nat.cast_zero,Nat.cast_sub q] at e
    linarith only [e]

variable {Y : Config} {A : Faceted Y}
theorem small_dev (g : Ready31 A) (P : Plan) (i j : Label) : |(P.face A i j).Δ| ≤ 31500000 := by
  have t : (4:ℝ) ≤ Assembly.deg A i := by exact_mod_cast g.four i
  have e : 0 < (Assembly.deg A i:ℝ) := by linarith
  have m : center A i ≤ Real.pi := (div_le_iff₀ e).mpr (by
    linarith only [mul_le_mul_of_nonneg_left t Real.pi_pos.le,Real.pi_pos])
  have b : 0 ≤ center A i := div_nonneg (by positivity) e.le
  rw [Plan.at_dev g]
  unfold dev tilt Corners.ang CaseGeometry.angle
  generalize _ / Real.sqrt _ = z
  exact abs_le.mpr ⟨by linarith [Real.arccos_nonneg z,Real.pi_lt_d2],
    by linarith [Real.arccos_le_pi z,Real.pi_lt_d2]⟩

structure Trade where
  J : ℕ
  K : ℕ
  P : ℕ
  a : ℕ
  u : ℕ
  v : ℕ
  y : ℕ
  tax : ℕ
  xs : List Sample
  ys : List Sample

namespace Trade
variable (d : Trade)
def check (U z b i : ℕ) :=
  mix d.J d.K U (G.byRow d.P) d.a d.u d.v d.y d.tax &&
  Nat.ble (21*(mx (point d.a z) d.y-mn (point d.a z) d.y)) (2*d.tax) &&
  checked d.xs (mat d.J b i) && checked d.ys (mat d.K b i)

structure Fits (A : Faceted Y) (P : Plan) (r s : Label) (b : ℕ) : Prop where
  -- The spoke index is supplied separately when applying the integer gate.
  left : Covered d.xs (P.face A r s) d.u
  right : Covered d.ys (P.face A r s) d.v
  coeff : (d.a:ℝ) = P.a r s
  spoke : money (G.get d.P b) ≤ P.sp r s

theorem sound {P : Plan} {r s : Label} {b i U z : ℕ}
    (g : Ready31 A) (hb : b<48) (hi : i<48) (h : d.check U z b i = true)
    (l : Covered d.xs (P.face A r s) d.u) (m : Covered d.ys (P.face A r s) d.v)
    (e : (d.a:ℝ) = P.a r s) (w : money (G.get d.P b) ≤ P.sp r s) :
    price U b i ≤ P.part A r s - P.base r s + requested z*(P.face A r s).Δ/3000000 := by
  simp only [check,Bool.and_eq_true,Nat.ble_eq] at h
  have t := mix_sound h.1.1.1 (show 48*b+i<2304 by omega) (lower h.1.2 l) (lower h.2 m)
    (error_of h.1.1.2 (small_dev g P r s))
  change price U b i ≤ fee _ _ _ _ (price (G.byRow d.P) b i) at t
  rw [matByRow d.P hb hi,e] at t
  unfold fee at t
  unfold Plan.part
  linarith only [t,w]
end Trade
end
end T31.Words
