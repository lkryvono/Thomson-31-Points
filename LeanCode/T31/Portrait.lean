module
public import T31.ChargesG
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Scheme
variable {Y : Config} {A : Faceted Y} {d : Scheme} {L : T31.Label → ℕ}
    {i j k : T31.Label}

structure Fitted (d : Scheme) (A : Faceted Y) (L : T31.Label → ℕ) : Prop where
  actual : Actual A
  sound : d.Sound
  small : ∀ i, color A i < d.h.size
  hue : ∀ i j k, A.atlas.Tri j i k → d.h.line (color A i) (color A j) (color A k) (L i)
  mir : ∀ i j k, A.atlas.Tri j i k → d.h.line (color A i) (color A k) (color A j) (L i)

namespace Fitted
variable (f : d.Fitted A L)
include f

theorem axis (t : A.atlas.Tri j i k) :
    d.h.axis (color A i) (color A j) (color A k) (color A (A.atlas.turn j k)) := by
  refine ⟨f.small _,f.small _,f.small _,f.small _,fun _ => ?_⟩
  have g := f.actual
  have r := (Ledger15.palette_color g.ready g.max g.eight).legal g.ready t
  obtain ⟨_,⟨a,b,c⟩,⟨u,v,_⟩,w⟩ := r
  exact ⟨le_trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)) w,
    by omega,by omega⟩

theorem extra (i j) :
    Proposal.odd (d.args A L).E i j = (d.args A L).E i j := by
  apply Proposal.preserved
  dsimp only [args]
  rw [← Int.cast_neg]
  exact_mod_cast ((f.sound.ink.extra _ _ _ _ (f.small i) (f.small j)
    (f.small (A.atlas.turn j i)) (f.small (A.atlas.turn i j))).1.trans
      (f.sound.ink.extra _ _ _ _ (f.small j) (f.small i)
        (f.small (A.atlas.turn j i)) (f.small (A.atlas.turn i j))).2)

theorem transfer (i j) :
    Proposal.odd (d.args A L).T i j = (d.args A L).T i j := by
  apply Proposal.preserved
  dsimp only [args]
  rw [Labels.rev Y j i]
  exact f.sound.ink.transfer _ _ (f.small _) (f.small _) _

theorem spoke (i j) :
    Proposal.odd (d.args A L).spoke i j = (d.args A L).spoke i j := by
  apply Proposal.preserved
  dsimp only [args]
  rw [Labels.rev Y j i,
    f.sound.rates.row _ _ _ _ (f.small j) (f.small i) (f.small _) (f.small _)]
  exact f.sound.rates.flip _ _ _ _ _ (f.small _) (f.small _) (f.small _) (f.small _) (f.sound.small _)

theorem portion (i j k) : (d.args A L).portion i j k =
    (d.s.share (color A i) (color A j) (color A k) : ℝ) := by
  apply Proposal.fixed
  dsimp only [args]
  exact_mod_cast (f.sound.rates.share _ _ _ (f.small i) (f.small j) (f.small k)).2

variable (T : Outer.Table)
theorem charge (t : A.atlas.Tri j i k) :
    ChargeAt d.palette (((d.args A L).plan A T).corner A i j k)
      (chord Y j k) (color A i) (color A j) (color A k) (color A (A.atlas.turn j k)) (L i) := by
  have c := f.small
  have g : 4 ≤ deg A i := f.actual.ready.four i
  refine ⟨f.hue i j k t,f.axis t,rfl,?_,?_,?_,?_⟩
  · have eq : color A i+4 = deg A i := Nat.sub_add_cancel g
    rw [eq];rfl
  · dsimp only [Plan.corner,Proposal.plan,args,palette,Hue.palette]
    rw [t.a.next]
  · dsimp only [Plan.corner,Plan.wire,Proposal.plan,palette,Hue.palette]
    rw [f.extra]
    dsimp only [args,Hue.tax]
    rw [t.rot.rot.a.next,
      f.sound.ink.debit _ _ _ _ (c k) (c j) (c (A.atlas.turn j k)) (c i)]
    push_cast
    ring
  · dsimp only [Plan.corner,Proposal.plan,palette,Hue.palette]
    rw [f.transfer]
    dsimp only [args]
    rw [t.rot.rot.a.next]

theorem chargeSwap (t : A.atlas.Tri j i k) :
    ChargeAt d.palette (((d.args A L).plan A T).corner A i j k)
      (chord Y j k) (color A i) (color A k) (color A j) (color A (A.atlas.turn j k)) (L i) := by
  obtain ⟨_,a,b,c,e,g,u⟩ := f.charge T t
  refine ⟨f.mir i j k t,?_,b,c,?_,?_,u⟩
  · obtain ⟨hi,hj,hk,ho,x⟩ := a
    refine ⟨hi,hk,hj,ho,fun y => ?_⟩
    obtain ⟨m,n,r⟩ := x y
    rw [add_right_comm _ (if color A k = 4 then 1 else 0)]
    exact ⟨m,fun z => (n z).symm,fun z w => r w z⟩
  · rw [e];exact congrArg (Int.cast (R:=ℝ)) (f.sound.ink.cost _ _ _ _ (f.hue i j k t))
  · rw [g]
    dsimp only [palette,Hue.palette,Hue.tax]
    rw [add_comm (d.h.debit _ _ _ _) (d.h.debit _ _ _ _),
      (f.sound.ink.extra _ _ _ _ (f.small j) (f.small k) (f.small i) (f.small _)).1]
end Fitted
end Scheme
end G16.Bridge
end
