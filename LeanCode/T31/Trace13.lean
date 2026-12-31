module
public import T31.Shift13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Words Speed
noncomputable section

def Piece.side (d : Piece) (t : Bool) := if t then d.u else d.l

theorem Piece.hit (d : Piece) {h : d.bounds = true} {r : ℝ} (m : (d.I h).tip r) :
    ∃ t, Fix.v (d.side t) = r := by
  rcases m with e|e
  · exact ⟨false,e.symm⟩
  · exact ⟨true,e.symm⟩

namespace Tag
variable (a : Tag)
def tick (T : Outer.Table) (L : Radius) (n W k y : ℕ) (b : Bool) :=
  Nat.beq (at64 n 0) (a.band.side b) && a.band.site T L a.poly n &&
    a.intercept W k && a.chargeOK y n

variable {a} {T : Outer.Table} {L : Radius} {n W k y : ℕ} {ch : Charge}
    {r extra x : ℝ} {b : Bool}
theorem at_tick (cert : Outer.verify T.h T.raw = true)
    (test : a.tick T L n W k y b = true) (u : a.Realizes ch r extra)
    {h : a.band.bounds = true} (tip : (a.band.I h).tip x) (eq : Fix.v (a.band.side b) = x) :
    Fix.G13.Track n (a.branch T L) (a.band.I h) x ∧
    Layer.Match W k (a.branch T L) (ch.const (a.branch T L).w) ∧
    ch.debit ≤ Words.money y + Fix.sc*(a.branch T L).tr.v x := by
  simp only [tick,Bool.and_eq_true,Nat.beq_eq] at test
  obtain ⟨⟨⟨p,z⟩,s⟩,t⟩ := test
  have e : Fix.v (at64 n 0) = x := by rw [p,eq]
  exact ⟨a.band.track cert z tip e _,matches_line u s T L,charge_ok u t x e T L⟩
end Tag

structure Trace where
  a : Tag
  b : Tag
  c : Tag
  data : Bool → Bool → Bool → Sample

namespace Trace
variable (d : Trace) (T : Outer.Table) (L : Radius)
def one (i j k : Bool) :=
  let t := d.data i j k
  let g := t.d.geom
  allowed d.a d.b d.c g.W &&
  d.a.tick T L (G.node g.N t.p) t.d.U t.k (G.get t.d.O (t.q%162)) i &&
  d.b.tick T L (G.node g.N t.u) t.d.B t.m (G.get t.d.S (t.q/162)) j &&
  d.c.tick T L (G.node g.N t.v) t.d.C t.n (G.get t.d.T (t.q/162)) k

structure Selection (s : Sector) (z : ℕ) : Prop where
  price : s.p = (T.c L).price
  first : d.a.Realizes s.A s.r (slope z/1000)
  next : d.b.Realizes s.B s.u 0
  last : d.c.Realizes s.C s.v 0
  x : s.r ∈ Set.Icc (Fix.v d.a.band.l) (Fix.v d.a.band.u)
  y : s.u ∈ Set.Icc (Fix.v d.b.band.l) (Fix.v d.b.band.u)
  w : s.v ∈ Set.Icc (Fix.v d.c.band.l) (Fix.v d.c.band.u)

variable {T L} {s : Sector} {z : ℕ} {d}
theorem eight (cert : Outer.verify T.h T.raw = true)
    (h : d.Selection T L s z) {i j k : Bool} (g : d.one T L i j k = true)
    {a : d.a.band.bounds = true} {b : d.b.band.bounds = true} {c : d.c.band.bounds = true}
    {x y w : ℝ}
    (xt : (d.a.band.I a).tip x) (xe : Fix.v (d.a.band.side i) = x)
    (yt : (d.b.band.I b).tip y) (ye : Fix.v (d.b.band.side j) = y)
    (wt : (d.c.band.I c).tip w) (we : Fix.v (d.c.band.side k) = w) :
    (d.data i j k).At s (d.a.branch T L) (d.b.branch T L) (d.c.branch T L)
      (d.a.band.I a) (d.b.band.I b) (d.c.band.I c) x y w := by
  simp only [one,Bool.and_eq_true] at g
  obtain ⟨⟨⟨e,px⟩,py⟩,pw⟩ := g
  obtain ⟨X,P,A⟩ := Tag.at_tick cert px h.first xt xe
  obtain ⟨Y,Q,B⟩ := Tag.at_tick cert py h.next yt ye
  obtain ⟨Z,R,C⟩ := Tag.at_tick cert pw h.last wt we
  refine ⟨X,Y,Z,allowed_ok e T L,P,Q,R,?_⟩
  unfold Sector.debit Page.debit
  linarith only [A,B,C]

def both (f : Bool → Bool) := f false && f true
theorem pick {f : Bool → Bool} (h : both f = true) (b : Bool) : f b = true := by
  rw [both,Bool.and_eq_true] at h
  cases b;exact h.1;exact h.2

variable (d T L)
def checks := d.a.band.bounds && d.b.band.bounds && d.c.band.bounds &&
  both fun i => both fun j => both (d.one T L i j)

theorem covered (cert : Outer.verify T.h T.raw = true) (u : d.checks T L = true)
    (h : d.Selection T L s z) {xs : List Sample}
    (l : ∀ i j k, d.data i j k ∈ xs) : Covered xs s z := by
  simp only [checks,Bool.and_eq_true] at u
  obtain ⟨⟨⟨a,b⟩,c⟩,f⟩ := u
  refine ⟨d.a.branch T L,d.b.branch T L,d.c.branch T L,d.a.band.I a,d.b.band.I b,d.c.band.I c,
    h.x,h.y,h.w,?_,d.a.nonneg T L,d.b.nonneg T L,d.c.nonneg T L,?_⟩
  · refine ⟨?_,?_,?_,h.first.fee,h.next.fee,h.last.fee,h.first.weight,?_,?_⟩
    · rw [h.price]; exact (T.c L).branch_matches _ _ h.first.inRegime
    · rw [h.price]; exact (T.c L).branch_matches _ _ h.next.inRegime
    · rw [h.price]; exact (T.c L).branch_matches _ _ h.last.inRegime
    · exact h.next.weight.trans (add_zero _)
    · exact h.last.weight.trans (add_zero _)
  · intro x xt y yt w wt
    obtain ⟨i,xe⟩ := d.a.band.hit xt
    obtain ⟨j,ye⟩ := d.b.band.hit yt
    obtain ⟨k,we⟩ := d.c.band.hit wt
    exact ⟨_,l i j k,eight cert h (pick (pick (pick f i) j) k) xt xe yt ye wt we⟩

end Trace
end
end T31.Axes
