module
public import T31.Portrait
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {Y : Config} {A : Faceted Y} {d : Scheme} {L : T31.Label → ℕ}
    {i j k p q : T31.Label} {r : Bool}

def Frame (A : Faceted Y) (i p j k q : T31.Label) (r : Bool) :=
  bif r then A.atlas.Tri k i j ∧ A.atlas.turn j i = p ∧ A.atlas.turn i k = q
  else A.atlas.Tri j i k ∧ A.atlas.turn i j = p ∧ A.atlas.turn k i = q

def Bid (d : Scheme) (i l p j k q : ℕ) (o : Orbit.Offer) :=
    d.target l p j k q o.u o.J ∧
    (d.target l p j k q o.v o.K ∨ (o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)) ∧
    o.a = d.s.share i j k ∧ o.P = d.s.row i j p k

namespace Scheme.Fitted
variable (f : d.Fitted A L) (T : Outer.Table)
include f

theorem call (t : Frame A i p j k q r) {z J : ℕ}
    (tgt : d.target (L i) (color A p) (color A j) (color A k) (color A q) z J) :
    Call d.palette (orient (((d.args A L).plan A T).face A i (bif r then k else j)) r) z J := by
  cases r
  · obtain ⟨t,rfl,rfl⟩ := t
    simp only [cond_true,cond_false,Plan.next_face _ t]
    exact ⟨_,_,_,_,_,_,_,_,_,tgt,f.charge T t,f.chargeSwap T t.rot.rot,f.charge T t.rot⟩
  · obtain ⟨t,rfl,rfl⟩ := t
    simp only [cond_true,cond_false,Plan.next_face _ t]
    exact ⟨_,_,_,_,_,_,_,_,_,tgt,f.chargeSwap T t,f.charge T t.rot,f.chargeSwap T t.rot.rot⟩

theorem data (t : Frame A i p j k q r) {o : Orbit.Offer}
    (b : Bid d (color A i) (L i) (color A p) (color A j) (color A k) (color A q) o) :
    let P := (d.args A L).plan A T
    let y := bif r then k else j
    let s := orient (P.face A i y) r
    Call d.palette s o.u o.J ∧
    (Call d.palette s o.v o.K ∨ (o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)) ∧
    (o.a:ℝ) = P.a i y ∧
    money (_root_.Speed.G.get o.P (d.bin (chord Y i j))) ≤ P.sp i j := by
  obtain ⟨u,v,a,e⟩ := b
  refine ⟨f.call T t u,v.imp_left (f.call T t),?_,?_⟩
  · dsimp only [Proposal.plan]
    rw [a,f.portion]
    cases r
    · obtain ⟨t,_,_⟩ := t
      simp only [cond_false,t.a.next]
    · obtain ⟨t,_,_⟩ := t
      simp only [cond_true,t.a.next]
      rw [(f.sound.rates.share _ _ _ (f.small i) (f.small j) (f.small k)).1]
  · dsimp only [Proposal.plan]
    rw [e,f.spoke]
    dsimp only [args]
    cases r
    · obtain ⟨t,rfl,_⟩ := t
      rw [t.a.next]
    · obtain ⟨t,rfl,_⟩ := t
      rw [t.rot.a.next,
        f.sound.rates.row _ _ _ _ (f.small i) (f.small j) (f.small k) (f.small _)]

theorem base (t : Frame A i p j k q r) :
    (((d.h.cost (L i) (color A j) (color A k) +
       d.h.debit (color A i) (color A j) (color A p) (color A k) : ℤ) : ℝ)) =
    ((d.args A L).plan A T).C i (bif r then k else j) + ((d.args A L).plan A T).D i j := by
  dsimp only [Proposal.plan,args]
  rw [Int.cast_add]
  cases r
  · obtain ⟨t,rfl,_⟩ := t
    rw [cond_false,t.a.next,f.sound.ink.debit _ _ _ _ (f.small i) (f.small j) (f.small _) (f.small k)]
  · obtain ⟨t,rfl,_⟩ := t
    rw [cond_true,t.rot.a.next,t.a.next,f.sound.ink.cost _ _ _ _ (f.mir i k j t)]
end Scheme.Fitted
end G16.Bridge
end
