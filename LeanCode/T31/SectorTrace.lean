module
public import T31.SectorRead
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane G16.Bridge G16.Bridge.Markets G16.Production G16.Production.TraceUse T31 T31.Axes T31.Rims T31.Words
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {a : Axis} {h : Hue} {p : Planes} {b : Radials} {g : Rail}
  {t : Till} {d : Issue} {r : Nat → Nat} {v : Limiter}
  {k i j o m n l P Q Z I J : Nat} {s : Sector} {target : Toll.Target}
  {rows : List Toll.Target} {T : Bridge.Target}
theorem Records.normal (g0 : Records a h p b g t d r v)
    (S : Physical s) (price : s.p = (b.T.c b.L).price)
    (A : ChargeAt (h.palette a.bin T) s.A s.r i j k o l)
    (B : ChargeAt (h.palette a.bin T) s.B s.u j i k target.q m)
    (C : ChargeAt (h.palette a.bin T) s.C s.v k i j target.p n)
    (sort : j≤k) (zlt : Z<256) (bill : target.u+1=query p.seek l j k Z)
    (mem : target ∈ rows) (hi : I<t.K) (hj : J<t.K)
    (pair : a.bin s.v*t.K+a.bin s.u=target.pair t.K I J) :
    ReadsAt ⟨t.K,rows⟩ b d.stock s Z target.J I J := by
  obtain ⟨x,X⟩ := g0.fits.span S.x
  obtain ⟨y,Y⟩ := g0.fits.span S.y
  obtain ⟨z,W⟩ := g0.fits.span S.z
  obtain ⟨w,e,f,sh⟩ := g0.angles.select A.1 B.1 C.1 sort zlt bill
  let ta := tag h a x i j k o l (alpha h l Z)
  let tb := tag h a y j i k target.q m (h.weight m)
  let tc := tag h a z k i j target.p n (h.weight n)
  have corners (u t0 t1 : Bool) : ∃ q : Place,
      Address q d.stock t.K I J target ∧ Corner b ta tb tc u t0 t1 (q.read d.stock blank) := by
    obtain ⟨page,slot,c⟩ := Zone.read S g0.fits.sorted g0.fits.short g0.entered.ready
      (X.near u) (Y.near t0) (W.near t1)
    rw [←g0.fits.count] at c
    have paid := g0.entered.billed
    rw [g0.entered.count] at paid
    obtain ⟨raw,q⟩ := charge c g0.entered.active paid W.bins Y.bins (W.range t1) (Y.range t0)
    exact ⟨_,address g0 c q sh C.2.1.2.2.2.1 B.2.1.2.2.2.1 pair,
      readCorner g0 X Y W A.2.1 B.2.1 C.2.1 c q sh⟩
  choose slots ok using corners
  refine ⟨⟨ta,tb,tc,slots⟩,target,mem,rfl,hi,hj,?_,fun u v w => (ok u v w).2,
    fun u v w => (ok u v w).1⟩
  exact ⟨price,realize X A sh.shift,realize Y B (add_zero _).symm,
    realize W C (add_zero _).symm,X.inside,Y.inside,W.inside⟩

theorem Records.prove (g0 : Records a h p b g t d r v)
    (small : h.size≤8) (bins : ∀ x, a.bin x<t.K) (maxbin : t.K ≤ 48)
    (ask : Ask p.seek T rows) (ok : Toll.Target.Pass d.a t.K rows) :
    Sectors (h.palette a.bin T) ⟨t.K,rows⟩ b d.stock := by
  refine ⟨ok,fun x => lt_of_lt_of_le (bins x) maxbin,?_⟩
  intro Y A act plan price y w edge rev z J s call
  have sp : Physical s := physical act plan edge rev
  have pr : s.p=(b.T.c b.L).price := by unfold s orient;cases rev <;> exact price
  obtain ⟨i,j,k,p0,q0,o,l,m,n,req,X,B,C⟩ := call
  have hp : p0<8 := lt_of_lt_of_le C.2.1.2.2.2.1 small
  have hq : q0<8 := lt_of_lt_of_le B.2.1.2.2.2.1 small
  obtain ⟨target,mem,rfl,lim,bill,v1,v2,v3⟩ := ask _ _ _ _ _ _ _ hp hq req
  cases e : Nat.blt k j || (Nat.beq k j && Nat.blt q0 p0) with
  | false =>
    simp only [e,cond_false] at bill v1 v2 v3
    have u : j≤k := by
      by_contra! h
      simp only [Nat.blt_eq.mpr h,Bool.true_or] at e
      contradiction
    rw [←v1] at C
    rw [←v2] at B
    exact .inl (g0.normal sp pr X B C u lim bill mem (bins _) (bins _)
      (by rw [Toll.Target.pair,v3];rfl))
  | true =>
    simp only [e,cond_true] at bill v1 v2 v3
    have u : k≤j := by
      simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at e
      omega
    rw [←v1] at B
    rw [←v2] at C
    exact .inr (g0.normal sp.perm pr (g0.angles.reflect X) C B u lim bill mem (bins _) (bins _)
      (by rw [Toll.Target.pair,v3];rfl))
end G16.Zone
end
