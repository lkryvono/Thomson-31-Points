module
public import T31.LegUse
public import T31.SliceGate
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane G16.Bridge G16.Production G16.Production.TraceUse T31 T31.Axes T31.Rims T31.Words _root_.Speed
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

def capacity (s : Pane.Sheet) (t : Till) (i : Nat) :=
  Nat.ble (Nat.add (s.colour i).start (s.colour i).n) t.count

structure Records (a : Axis) (h : Hue) (p : Planes) (b : Radials) (g : Rail)
    (t : Till) (d : Issue) (r : Nat → Nat) (v : Limiter) : Prop where
  fits : a.Fits g t
  entered : Entered d d.s r g t
  approaches : Approaches d
  span : d.s.grid.n=g.n
  width : d.s.grid.W=b.W
  size : h.size=t.c
  limits : Scope (capacity d.s t) 0 d.s.length
  angles : Angles p h d.s b
  equip : Equipped v a h d.s b
  paid : ChargedTips v h p d.s t

variable {a : Axis} {h : Hue} {p : Planes} {b : Radials} {g : Rail}
  {t : Till} {d : Issue} {r : Nat → Nat} {v : Limiter}
  {page slot pair raw x y z k i j o m n l P Q Z u w e f : Nat}
  {target : Toll.Target} {A B C : Bool}

theorem rim (sh : Approaches d) (atPage : page<d.frames)
    (idx : slot%162+(d.b page).shift=x) (q : Colour) :
    G.get ((d.b page).rim q) (slot%162) = rimPay q x := by
  have v := sh _ (Nat.zero_le _) atPage
  simp only [activeShift,Bool.or_eq_true,Nat.beq_eq] at v
  unfold Frame.rim rimPay
  rcases v with v | v
  · have u : x<162 := by omega
    rw [v,Nat.blt_eq.mpr u,show x=slot%162 by omega];rfl
  · have u : Nat.blt x 162=false :=
      Bool.eq_false_iff.mpr (fun f => by have := Nat.blt_eq.mp f;omega)
    rw [v,u,show Nat.sub x 162=slot%162 from (show x-162=slot%162 by omega)]
    rfl

def pick (page slot pair raw P Q i w e f : Nat) : Place :=
  ⟨page,slot,pair,raw,P,Q,i,w,e,f⟩
theorem address (g0 : Records a h p b g t d r v)
    (a1 : Positioned (view d r) t.n y z x page slot)
    (a2 : Charged (view d r) t d.a pair z y page slot raw)
    (sh : Shine p h d.s b i j k l m n Z target.u w e f)
    (hp : target.p<h.size) (hq : target.q<h.size)
    {I J : Nat} (eq : pair=target.pair t.K I J) :
    Address (pick page slot pair raw target.p target.q (p.idx i j k) w e f) d.stock t.K I J target := by
  have sel := Nat.blt_eq.mp sh.active
  have c := Nat.ble_eq.mp (g0.limits _ (Nat.zero_le _) sel)
  change (d.s.colour (p.idx i j k)).start+(d.s.colour (p.idx i j k)).n ≤ t.count at c
  have cw := sh.a
  have low : (d.s.colour (p.idx i j k)).start+w < (d.a pair).rate.length := by
    rw [a2.stop];omega
  rw [g0.size,←a2.dim] at hp hq
  have num := a2.room
  rw [←g0.entered.count] at num
  exact ⟨⟨a1.bound,num,a1.localSlot,a1.live,a2.index,hp,hq,sel,sh.a,sh.f,sh.g,low,
    a2.cost,rfl⟩,eq,sh.line,rfl,rfl⟩

end G16.Zone
end
