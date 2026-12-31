module
public import T31.Survey
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Card
variable {Y : Config} {A : Faceted Y} {i : T31.Label} {v u : ℕ → T31.Label}
    {r : Bool} {c : Card} {d : Scheme} {x : Orbit.Wheel}

theorem schedule (f : d.Fitted A (tint d.h.size A)) (T : Outer.Table)
    (g : c.Has A i v r) (s : c.Explains d x) :
    Schedule d.palette A ((d.args A (tint d.h.size A)).plan A T) i x v r := by
  let L := tint d.h.size A
  let P := (d.args A L).plan A T
  have b := s.check
  simp only [check,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at b
  have len := b.1.2
  have l : L i = c.l := (survey g s).2.1
  have frame := g.tour.frame f.actual.ready g.wrap
  refine ⟨g.count.symm.trans len.symm,?_,?_⟩
  · have total : ((Slip.sum (c.pay d.h) c.n : ℤ):ℝ) =
        ∑ y ∈ A.neighbors i, P.base i y := by
      rw [Slip.sum_eq,Int.cast_sum]
      simp only [Plan.base,sum_add_distrib,g.tour.faceSum (P.C i),g.tour.spokeSum (P.D i)]
      rw [← sum_add_distrib,g.count]
      refine sum_congr rfl fun h _ => ?_
      dsimp only [pay,prev]
      rw [←l,g.mid,g.count,g.color,g.color,g.color]
      exact f.base T (frame h)
    exact le_trans (Int.cast_le.mpr b.2) total.le
  · intro a h ht
    have e := s.positions a h (ht.trans_eq len)
    unfold prev at e
    rw [←l,g.mid,g.count,g.color,g.color,g.color,g.color] at e
    exact f.data T (frame h) e

def Signature (d : Scheme) (x : Orbit.Wheel) (name : ℕ) :=
  ∃ c : Card, c.Explains d x ∧ ∃ k r, c.checkName name k r = true
def Fits (d : Scheme) (x : Orbit.Wheel) (names : ℕ) :=
  Signature d x (_root_.Speed.field names 48 0) ∧ Signature d x (_root_.Speed.field names 48 1)
def Seating (d : Scheme) (p : Orbit.Pool) (g : Orbit.Group) (l u : ℕ) :=
  ∀ j, l≤j → j<u → Fits d (g j) (p.get j)

variable {pool : Orbit.Pool} {paths : Orbit.Group} {j w y : ℕ}
theorem seated (a : Actual A) (turns : Tours) (seen : Seen A i y u) (cw : Corresponds y w)
    (ok : Seating d pool paths 0 pool.size) (pair : pool.matching j w = true) :
    ∃ c s r, Has c A i (order u (deg A i) s r) r ∧ c.Explains d (paths j) := by
  simp only [Orbit.Pool.matching,Bool.and_eq_true,Nat.blt_eq,Bool.or_eq_true,Nat.beq_eq] at pair
  obtain ⟨⟨lt,eq⟩,_⟩ := pair
  obtain ⟨f,g⟩ := ok j (Nat.zero_le _) lt
  have sig : Signature d (paths j) (_root_.Speed.field w 48 0) :=
    eq.elim (fun h => Eq.mpr (congrArg (Signature d (paths j)) h) f) (fun h => Eq.mpr (congrArg (Signature d (paths j)) h) g)
  obtain ⟨c,m,k,r,t⟩ := sig
  obtain ⟨s,r,e⟩ := see a turns seen cw t
  exact ⟨_,_,_,e,m⟩
end Card
end G16.Bridge
end
