module
public import T31.SectorSlot
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane G16.Bridge G16.Production G16.Production.TraceUse T31 T31.Axes T31.Rims T31.Words _root_.Speed
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {a : Axis} {h : Hue} {p : Planes} {b : Radials} {g : Rail}
  {t : Till} {d : Issue} {r : Nat → Nat} {v : Limiter}
  {page slot pair raw x y z k i j o m n l P Q Z u w e f : Nat}
  {target : Toll.Target} {A B C : Bool} {s : Sector}
open Axis (tip)

theorem readCorner (g0 : Records a h p b g t d r v)
    (X : a.Span g t s.r x) (Y : a.Span g t s.u y) (W : a.Span g t s.v z)
    (ha : h.axis i j k o) (hb : h.axis j i k Q) (hc : h.axis k i j P)
    (a1 : Positioned (view d r) t.n (tip y B) (tip z C) (tip x A) page slot)
    (a2 : Charged (view d r) t d.a pair (tip z C) (tip y B) page slot raw)
    (sh : Shine p h d.s b i j k l m n Z u w e f) :
    Corner b (tag h a x i j k o l (alpha h l Z))
      (tag h a y j i k Q m (h.weight m)) (tag h a z k i j P n (h.weight n)) A B C
      ((pick page slot pair raw P Q (p.idx i j k) w e f).read d.stock blank) := by
  let c := d.s.colour (p.idx i j k)
  let F := d.b page
  let V := (d.a pair).debit raw
  have E : d.s.grid.n=t.n := g0.span.trans g0.fits.count.symm
  have sx : x+1<d.s.grid.n := g0.span.symm ▸ X.bound
  have sy : y+1<d.s.grid.n := g0.span.symm ▸ Y.bound
  have sz : z+1<d.s.grid.n := g0.span.symm ▸ W.bound
  have ax : tip x A < d.s.grid.n := g0.span.symm ▸ (X.near A).bound
  have ay : tip y B < d.s.grid.n := g0.span.symm ▸ (Y.near B).bound
  have az : tip z C < d.s.grid.n := g0.span.symm ▸ (W.near C).bound
  have bx : (F.get d.s.grid.n slot).a = tip x A := a1.first
  have by' : (F.get d.s.grid.n slot).b = tip y B := by rw [E];exact a1.next
  have bz : (F.get d.s.grid.n slot).c = tip z C := by rw [E];exact a1.last
  have q : slot/162<6 := by have := a1.localSlot;omega
  refine ⟨g0.width,?_,?_,?_⟩
  · change Hit b _ _ _ (G.node d.s.grid.N (F.get d.s.grid.n slot).a) c.U w
      (G.get (F.rim c) (slot%162))
    have inv : slot%162+(d.b page).shift=tip x A := a1.first
    have eq : G.get (F.rim c) (slot%162)=rimPay c (tip x A) :=
      rim g0.approaches a1.bound inv c
    rw [bx,eq]
    exact g0.equip.hit ha sx X.valid (g0.paid.first sh.active ha ax) sh.main
  · change Hit b _ _ _ (G.node d.s.grid.N (F.get d.s.grid.n slot).b) c.B e
      (G.get (G.get (V.Q Q) (6*(c.start+w)) * G.ones 6) (slot/162))
    have u : V.Q Q=t.right (tip y B) Q := a2.snd _ (g0.size ▸ hb.2.2.2.1)
    rw [by',u,Toll.constant (G.get (t.right (tip y B) Q) (6*(c.start+w))) _ q (CAP.slot_lt _ _ _)]
    exact g0.equip.hit hb sy Y.valid (g0.paid.next sh.active ha hb ay sh.a) sh.next
  · change Hit b _ _ _ (G.node d.s.grid.N (F.get d.s.grid.n slot).c) c.D f
      (G.get (G.get (V.P P) (6*(c.start+w)) * G.ones 6) (slot/162))
    have u : V.P P=t.left (tip z C) P := a2.fst _ (g0.size ▸ hc.2.2.2.1)
    rw [bz,u,Toll.constant (G.get (t.left (tip z C) P) (6*(c.start+w))) _ q (CAP.slot_lt _ _ _)]
    exact g0.equip.hit hc sz W.valid (g0.paid.last sh.active ha hc az sh.a) sh.last
end G16.Zone
end
