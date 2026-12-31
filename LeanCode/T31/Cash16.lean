module
public import T31.HitRails

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face
noncomputable section

/-- Rational polynomials in units of one price tick. -/
def unitJet (p : RP) := Jet.scale (1/P16.S) p.jet

theorem unitAt (p : RP) (r : ℝ) : (unitJet p).At r := (p.jet_at r).scale _
theorem unit_v (p : RP) (r : ℝ) : P16.S * (unitJet p).v r = p.atR r := by
  change P16.S * (1/P16.S * p.atR r) = p.atR r
  rw [← mul_assoc, mul_one_div_cancel P16.pos.ne',one_mul]

def paid (p : RP) (x n : ℕ) := node (value x) (p.below (value n))
theorem paid_ok {p : RP} {x n : ℕ} (h : paid p x n = true) :
    Fix.amt n ≤ P16.S * (unitJet p).v (Fix.v x) := by
  have t := RP.below_ok (node_ok h)
  rw [real_value] at t
  rw [unit_v]
  simpa only [value,Int.cast_sub,Int.cast_natCast,Fix.amt] using t

/-- Refine only the univariate polynomial gate, without changing its upper bound. -/
inductive Partition where
  | one
  | two (k : ℤ) (left right : Partition)

def Partition.check (f : ℤ → ℤ → Bool) : Partition → ℤ → ℤ → Bool
  | .one,a,b => f a b
  | .two k l r,a,b => l.check f a k && r.check f k b

theorem Partition.hit {f : ℤ → ℤ → Bool} {a b : ℤ} {r : ℝ}
    (l : dec a ≤ r) (u : r ≤ dec b) {q : Partition} (g : q.check f a b = true) :
    ∃ x y, dec x ≤ r ∧ r ≤ dec y ∧ f x y = true := by
  induction q generalizing a b with
  | one => exact ⟨_,_,l,u,g⟩
  | two k left right il ir =>
    rw [Partition.check,Bool.and_eq_true] at g
    rcases le_total r (dec k) with h|h
    · exact il l h g.1
    · exact ir h u g.2

def costs (p : RP) (n : ℕ) (a b : ℤ) :=
  Rims.strip a b (p.d.d.above (get n 7))

theorem costs_ok {p : RP} {n : ℕ} {a b : ℤ} {r : ℝ} (l : dec a ≤ r) (u : r ≤ dec b)
    (h : costs p n a b = true) : (unitJet p).dd r ≤ Fix.v (Speed.at64 n 7) := by
  have t := RP.above_ok (strip_ok h l u)
  rw [← real_get]
  change 1/P16.S * p.d.d.atR r ≤ (get n 7:ℝ)/P16.S
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right t P16.pos.le

def field (T : Outer.Table) (L : Radius) (z n : ℕ) (a b : ℤ) :=
  T.span L z (band16 a b n)

/-- Curvature and transfer use separate tests. Thus all transfers in a
label table may share one copy of the physical polynomial evidence. -/
theorem range {T : Outer.Table} {L : Radius} {z n : ℕ} {p : RP} {a b : ℤ}
    (cert : Outer.verify T.h T.raw = true) {q : Partition}
    (geom : q.check (field T L z n) a b = true)
    (tr : q.check (costs p n) a b = true) {r : ℝ}
    (hr : 0<r) (l : dec a ≤ r) (u : r ≤ dec b) (w : ℝ) :
    Fix.Cell n ((T.c L).branch z (unitJet p) w) r := by
  obtain ⟨i,j,x,y,h⟩ := Partition.hit l u geom
  obtain ⟨d,e,m,v,g⟩ := Partition.hit l u tr
  exact range16 cert h hr x y _ _ (costs_ok m v g)

end
end T31.Axes
