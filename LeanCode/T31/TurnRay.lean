module
public import T31.UseRay
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane G16.Bridge G16.Bridge.Markets G16.Production T31 T31.Axes T31.Rims T31.Words
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {p : Planes} {h : Hue} {s : Pane.Sheet} {b : Radials}
  {i j k o l m n z u : Nat} {t : Bridge.Target} {a : Axis} {q : Charge} {r : ℝ}

theorem axis_flip (w : h.axis i j k o) : h.axis i k j o := by
  obtain ⟨x,y,z,v,f⟩ := w
  refine ⟨x,z,y,v,fun h => ?_⟩
  obtain ⟨r,s,t⟩ := f h
  exact ⟨by omega,fun d => (s d).symm,fun u v => t v u⟩

theorem Angles.reflect (g : Angles p h s b)
    (w : ChargeAt (h.palette a.bin t) q r i j k o l) :
    ChargeAt (h.palette a.bin t) q r i k j o l := by
  obtain ⟨x,y,z,d,e,f,u⟩ := w
  obtain ⟨hi,hj,hk,hl,L⟩ : h.line i j k l := x
  have v := triple g hi hj hk
  have v := (Bool.and_eq_true_iff.mp v).1
  obtain ⟨v1,v2⟩ := Bool.and_eq_true_iff.mp v
  have a1 := of_decide_eq_true (lane v1 _ y.2.2.2.1)
  have a2 := lane v2 l hl
  simp only [L,cond_true,Bool.and_eq_true,decide_eq_true_eq] at a2
  refine ⟨⟨hi,hk,hj,hl,a2.1⟩,axis_flip y,z,d,?_,?_,u⟩
  · change q.c=(h.cost l k j:ℝ)
    rw [←a2.2];exact e
  · change 2*q.debit=(h.tax i k j o:ℝ)
    rw [←a1];exact f

def tag (h : Hue) (a : Axis) (j0 i j k o l v : Nat) : Tag :=
  ⟨a.band j0,h.poly i o (a.upper j0),v,i+4,h.cost l j k,h.tax i j k o⟩
theorem realize {g : Rail} {d : Till} {x v : Nat} {δ : ℝ}
    (span : a.Span g d r x)
    (w : ChargeAt (h.palette a.bin t) q r i j k o l)
    (eq : (v:ℝ)/10000000 = (h.weight l:ℝ)/10000000 + δ) :
    (tag h a x i j k o l v).Realizes q r δ := by
  refine ⟨span.regime,?_,w.2.2.2.1,w.2.2.2.2.1,?_,w.2.2.2.2.2.1⟩
  · rw [w.2.2.1];exact eq
  · change (unitJet (h.poly i o (a.upper x))).v r=q.t
    rw [←span.branch];exact w.2.2.2.2.2.2.symm

def RayHit (b : Radials) (main : Bool) (W j a b0 : Nat) (c : Int) :=
  (⟨W,j,a,b0,c⟩ : Line) ∈ b.lines main
structure Shine (p : Planes) (h : Hue) (s : Pane.Sheet) (b : Radials) (i j k l m n z u : Nat)
    (x y v : Nat) : Prop where
  active : used p s i j k=true
  line : (s.colour (p.idx i j k)).start+x=u
  a : x<(s.colour (p.idx i j k)).n
  f : y<(s.colour (p.idx i j k)).m
  g : v<(s.colour (p.idx i j k)).r
  shift : (alpha h l z:ℝ)/10000000 = (h.weight l:ℝ)/10000000 + slope z/1000
  main : RayHit b true (s.colour (p.idx i j k)).U x (alpha h l z) (i+4) (h.cost l j k)
  next : RayHit b false (s.colour (p.idx i j k)).B y (h.weight m) (j+4) (h.cost m i k)
  last : RayHit b false (s.colour (p.idx i j k)).D v (h.weight n) (k+4) (h.cost n i j)

theorem shiftOK (h0 : 1000000 ≤ Nat.add (h.weight l) (Nat.mul z 10000)) :
    (alpha h l z:ℝ)/10000000 = (h.weight l:ℝ)/10000000 + slope z/1000 := by
  change (((h.weight l+z*10000-1000000:Nat):ℝ)/10000000) = _
  change 1000000 ≤ h.weight l+z*10000 at h0
  rw [Nat.cast_sub h0]
  unfold Words.slope
  push_cast
  ring

theorem Angles.select (g : Angles p h s b)
    (x : h.line i j k l) (y : h.line j i k m) (v : h.line k i j n)
    (sort : j≤k) (bound : z<256) (q : u+1=query p.seek l j k z) :
    ∃ r t w, Shine p h s b i j k l m n z u r t w := by
  obtain ⟨hi,hj,hk,hl,L⟩ := x
  have e := (Bool.and_eq_true_iff.mp (triple g hi hj hk)).2
  rw [Nat.ble_eq.mpr sort,cond_true] at e
  obtain ⟨E,F⟩ := Bool.and_eq_true_iff.mp e
  have mid := lane E _ hl
  simp only [L,cond_true,Bool.and_eq_true] at mid
  have main := lane mid.2 _ bound
  simp only [centreLine,←q,Nat.blt_eq.mpr (Nat.zero_lt_succ u),cond_true,
    Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] at main
  rw [mid.1,cond_true] at F
  have Y := lane (Bool.and_eq_true_iff.mp F).1 _ y.2.2.2.1
  have V := lane (Bool.and_eq_true_iff.mp F).2 _ v.2.2.2.1
  simp only [flankLine,y.2.2.2.2,v.2.2.2.2,cond_true,Bool.and_eq_true,Nat.blt_eq] at Y V
  exact ⟨_,_,_,mid.1,main.1.1.1,main.1.1.2,Y.1,V.1,shiftOK main.1.2,
    listed main.2,listed Y.2,listed V.2⟩
end G16.Zone
end
