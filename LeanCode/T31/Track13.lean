module
public import T31.Field13

@[expose] public section
namespace T31.Axes
open Rims Outer Face
noncomputable section

/-- An interpolation segment is wholly within one physical regime. Its
endpoints are not required to own the regime at discontinuities. -/
structure Piece where
  l : ℕ
  u : ℕ
  z : ℕ
  q : Partition

namespace Piece
variable (d : Piece)
def bounds := Nat.ble 288230381151711744 d.l && Nat.blt d.l d.u && Nat.ble d.u 288230387151711744

def site (T : Outer.Table) (L : Radius) (p : RP) (n : ℕ) :=
  T.endpoint L d.z (tip13 n) &&
  Nat.ble (Speed.at64 n 4) d.l && Nat.ble d.u (Speed.at64 n 5) &&
  d.q.check (field13 T L d.z n) (value d.l) (value d.u) &&
  d.q.check (joint T L d.z p n) (value d.l) (value d.u)

theorem width (h : d.bounds = true) : Fix.v d.l < Fix.v d.u := by
  simp only [bounds,Bool.and_eq_true,Nat.blt_eq] at h
  have e : (d.l:ℝ)<d.u := by exact_mod_cast h.1.2
  exact div_lt_div_of_pos_right (sub_lt_sub_right e (Speed.C:ℝ)) Fix.pos

def I (h : d.bounds = true) : Interval := ⟨_,_,d.width h⟩
theorem interval {h : d.bounds = true} {r : ℝ} (t : r ∈ (d.I h).pts) :
    0<r ∧ (Jet.dot.v r)^2 < 1 := by
  have g : Fix.v d.l ≤ r ∧ r ≤ Fix.v d.u := t
  have z := h
  simp only [bounds,Bool.and_eq_true,Nat.ble_eq] at z
  have l := (show 0.5 ≤ Fix.v 288230381151711744 by norm_num [Fix.v,Fix.sc,Speed.C]).trans
    ((Fix.mono z.1.1).trans g.1)
  have u := g.2.trans ((Fix.mono z.2).trans
    (by norm_num [Fix.v,Fix.sc,Speed.C] : Fix.v 288230387151711744 ≤ 1.1))
  refine ⟨by linarith only [l],?_⟩
  change (1-r^2/2)^2 < 1
  rw [sq_lt_one_iff_abs_lt_one,abs_lt]
  constructor <;> nlinarith only [l,u]

variable {T : Outer.Table} {L : Radius} {p : RP} {n : ℕ} {a : ℝ}

theorem track (cert : Outer.verify T.h T.raw = true) (check : d.site T L p n = true)
    {h : d.bounds = true} (tip : (d.I h).tip a) (pos : Fix.v (Speed.at64 n 0) = a) (w : ℝ) :
    Fix.G13.Track n ((T.c L).branch d.z (unitJet p) w) (d.I h) a := by
  simp only [site,Bool.and_eq_true,Nat.ble_eq] at check
  obtain ⟨⟨⟨⟨k,l⟩,u⟩,f⟩,b⟩ := check
  have v := d.interval (Interval.tip_mem tip)
  have e := node13 cert k (pos.symm ▸ v.1) (unitJet p) w
  rw [pos] at e
  refine ⟨e,tip,fun r hr => (T.c L).branch_at _ _ (d.interval hr).1 (unitAt _ _),
    fun _ hr => d.interval hr,?_⟩
  intro r hr
  have m : Fix.v d.l ≤ r ∧ r ≤ Fix.v d.u := hr
  exact data13 cert f b (d.interval hr).1 (by rw [real_value];exact m.1)
    (by rw [real_value];exact m.2) ⟨(Fix.mono l).trans m.1,m.2.trans (Fix.mono u)⟩ w
end Piece
end
end T31.Axes
