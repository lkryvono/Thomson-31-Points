module
public import T31.Signed16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face
noncomputable section

/-- Thin13 stores a joint upper bound for the univariate curvature and the
transfer curvature. Test their sum, so there is just one rounding step. -/
def joint (T : Outer.Table) (L : Radius) (z : ℕ) (p : RP) (n : ℕ) (a b : ℤ) :=
  Rims.strip a b (((T.A L z).d.d.add p.d.d).aboveInv (get n 6)) 4500

variable {T : Outer.Table} {L : Radius} {z n : ℕ} {a b : ℤ} {p : RP} {r : ℝ}
theorem joint_ok (cert : Outer.verify T.h T.raw = true) (check : joint T L z p n a b = true)
    (hr : 0<r) (ha : dec a ≤ r) (hb : r ≤ dec b) :
    ((T.c L).φ z).dd r + (unitJet p).dd r ≤ Fix.v (Speed.at64 n 6) := by
  have h := RP.aboveInv_ok (strip_ok check ha hb) hr
  rw [RP.eval_add,add_right_comm,T.dd_A cert hr] at h
  rw [← real_get,dec,le_div_iff₀ P16.pos,add_mul,mul_comm _ P16.S]
  change P16.S * _ + (1/P16.S*p.d.d.atR r)*P16.S ≤ _
  rw [mul_right_comm,one_div,inv_mul_cancel₀ P16.pos.ne',one_mul]
  exact h

/-- The extra three fields support the common R6.Table.span test. -/
def rail13 (n : ℕ) (a b : ℤ) : Outer.Band :=
  ⟨a,b,get n 6,-100000000000000,get n 10,get n 11,get n 12,-100000000000000,
    get n 13,get n 7,get n 8,get n 9⟩

def field13 (T : Outer.Table) (L : Radius) (z n : ℕ) (a b : ℤ) :=
  T.span L z (rail13 n a b)

theorem data13 {q : Partition}
    (cert : Outer.verify T.h T.raw = true) (geom : q.check (field13 T L z n) a b = true)
    (tr : q.check (joint T L z p n) a b = true)
    (hr : 0<r) (ha : dec a ≤ r) (hb : r ≤ dec b)
    (coord : Fix.Fits (Speed.iv n 4) r) (w : ℝ) :
    Fix.G13.Data n ((T.c L).branch z (unitJet p) w) r := by
  obtain ⟨x,y,hx,hy,h⟩ := Partition.hit ha hb geom
  obtain ⟨u,v,hu,hv,t⟩ := Partition.hit ha hb tr
  have g := T.rail cert (i:=rail13 n x y) h hr hx hy
  simp only [rail13,real_get] at g
  exact ⟨coord,joint_ok cert t hr hu hv,g.β0,fun _ => g.μ0,g.β.2,fun _ => g.μ,g.μ2.2⟩

end
end T31.Axes
