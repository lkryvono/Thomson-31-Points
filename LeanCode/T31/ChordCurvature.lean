module
public import T31.ChordJet

@[expose] public section

/-! P10. One closed extension per interval. A short and a long interval
can use different values at their shared endpoint. Matching to the
physical price is required only for the actual edge. -/
namespace T31.Face
noncomputable section
open Real CaseGeometry

structure Branch where
  φ : Jet
  β : Jet
  μ : Jet
  tr : Jet
  w : ℝ

namespace Branch
open Jet

def raw (i : Branch) (r u v : ℝ) :=
  i.φ.v r + i.β.v r*(u^2+v^2) + i.μ.v r*(r^2-u^2-v^2)/(u*v)

def Matches (i : Branch) (p : Price) (r : ℝ) : Prop :=
  i.φ.v r = p.rem r / 2 + (if r ≤ C then p.κ * p.G r * ((0.980+r^2)/2)
    else (p.intercept r - p.slope r * p.bound r 0)/2) ∧
  i.β.v r = (if r ≤ C then -(p.κ*p.G r) else -(p.slope r*p.lam r)) ∧
  i.μ.v r = (if r ≤ C then 0 else p.M r)

theorem Matches.raw_eq {i : Branch} {p : Price} {r : ℝ} (h : i.Matches p r) (u v : ℝ) :
    i.raw r u v = p.part r u v := by
  rw [raw,h.1,h.2.1,h.2.2,Price.part]
  split <;> ring

def side (i : Branch) (r u v : ℝ) :=
  i.raw r u v + i.tr.v r + i.w * angle (dot.v r) (dot.v u) (dot.v v)

def value (i j k : Branch) (r u v : ℝ) :=
  i.side r u v + j.side u v r + k.side v r u

theorem physical {i j k : Branch} {p : Price} {r u v : ℝ}
    (hi : i.Matches p r) (hj : j.Matches p u) (hk : k.Matches p v) :
    value i j k r u v = p.F r u v + i.tr.v r + j.tr.v u + k.tr.v v +
      i.w * angle (dot.v r) (dot.v u) (dot.v v) +
      j.w * angle (dot.v u) (dot.v v) (dot.v r) +
      k.w * angle (dot.v v) (dot.v r) (dot.v u) := by
  unfold value side Price.F
  rw [hi.raw_eq,hj.raw_eq,hk.raw_eq]
  ring

theorem rotate (i j k : Branch) (r u v : ℝ) : value j k i u v r = value i j k r u v := by
  unfold value; ring

def At (i : Branch) (r : ℝ) := i.φ.At r ∧ i.β.At r ∧ i.μ.At r ∧ i.tr.At r

def main (i : Branch) (u v : ℝ) : Jet :=
  ((i.φ.add (scale (u^2+v^2) i.β)).add (scale (1/(u*v))
    (i.μ.mul (square.add (constant (-(u^2+v^2))))))).add i.tr

def other (j : Branch) (u v : ℝ) : Jet :=
  (((constant (j.φ.v u + j.β.v u*v^2 + j.tr.v u)).add (scale (j.β.v u) square)).add
    (scale (j.μ.v u*(u^2-v^2)/v) recip)).add (scale (-j.μ.v u/v) linear)

def algebra (i j k : Branch) (u v : ℝ) :=
  ((i.main u v).add (j.other u v)).add (k.other v u)
def angular (i j k : Branch) (x y : ℝ) :=
  ((scale i.w ((own x y).comp dot)).add (scale j.w ((off x y).comp dot))).add
    (scale k.w ((off y x).comp dot))
def slice (i j k : Branch) (u v : ℝ) :=
  (algebra i j k u v).add (angular i j k (dot.v u) (dot.v v))

variable (i j k : Branch) {r u v : ℝ}

theorem main_val (u v r : ℝ) : (i.main u v).v r = i.raw r u v + i.tr.v r := by
  simp only [main,raw,add,scale,mul,square,constant,div_eq_mul_inv]
  ring

theorem other_val (hr : r ≠ 0) (u v : ℝ) :
    (j.other u v).v r = j.raw u v r + j.tr.v u := by
  simp only [other,raw,add,scale,square,constant,recip,linear,id,div_eq_mul_inv,mul_inv]
  field_simp
  ring

theorem slice_val (hr : r ≠ 0) (u v : ℝ) :
    (slice i j k u v).v r = value i j k r u v := by
  have swap : k.raw v r u = k.raw v u r := by unfold raw; rw [mul_comm r u]; ring
  simp only [slice,algebra,angular,add,scale,comp,own,off,main_val,other_val _ hr,value,side,swap]
  rw [angle_swap (dot.v u) (dot.v r) (dot.v v)]
  ring

theorem other_at (hr : r ≠ 0) (u v : ℝ) : (j.other u v).At r :=
  (((constant_at _ _).add ((square_at _).scale _)).add ((recip_at hr).scale _)).add
    ((linear_at _).scale _)

theorem slice_at (hi : i.At r) (hr : r ≠ 0)
    (hz : (dot.v r)^2 < 1) (hx : (dot.v u)^2 < 1) (hy : (dot.v v)^2 < 1)
    (h : 0 < Δ (dot.v r) (dot.v u) (dot.v v)) : (slice i j k u v).At r := by
  have m : (i.main u v).At r := ((hi.1.add (hi.2.1.scale _)).add
    ((hi.2.2.1.mul ((square_at _).add (constant_at _ _))).scale _)).add hi.2.2.2
  have a : (algebra i j k u v).At r := (m.add (j.other_at hr _ _)).add (k.other_at hr _ _)
  have h₁ : 0 < Δ (dot.v u) (dot.v r) (dot.v v) := by rw [Δ_swap, Δ_rot]; exact h
  have h₂ : 0 < Δ (dot.v v) (dot.v r) (dot.v u) := by rw [← Δ_rot]; exact h
  exact a.add ((((own_at hx hy h).comp (dot_at _)).scale _).add
    (((off_at hz hy h₁).comp (dot_at _)).scale _)|>.add
      (((off_at hz hx h₂).comp (dot_at _)).scale _))

/- The non-angular pure derivative of the energy of a face, including the transfer. -/
set_option maxHeartbeats 600000 in
theorem algebra_dd (hr : r ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    (algebra i j k u v).dd r =
    i.φ.dd r + i.β.dd r*(u^2+v^2) + 2*(j.β.v u + k.β.v v) +
    ((i.μ.mul square).dd r - i.μ.dd r*(u^2+v^2))/(u*v) +
    2*(u*j.μ.v u - v*k.μ.v v)*(u^2-v^2)/(r^3*u*v) + i.tr.dd r := by
  simp only [algebra,main,other,add,mul,constant,scale,square,recip,linear]
  field_simp
  ring

end Branch
end
end T31.Face

-- The local theorem audit includes private lemmas.
