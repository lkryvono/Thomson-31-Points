module
public import T31.R6.Ready
public import T31.R6.Degrees

@[expose] public section
namespace T31.Rims
open Face
set_option maxHeartbeats 1300000
noncomputable section
namespace Spec
def rev (s : Spec) : Spec := ⟨s.a,s.c,s.b,s.x,s.w,s.y,s.l,s.n,s.m⟩
variable {s : Spec} {p : Rates} {D : Plan}
theorem Valid.rev (h : s.Valid p) : s.rev.Valid p := by
  obtain ⟨⟨a,b,c⟩,x,y,w,q,u,v,l,m,n⟩ := h
  refine ⟨⟨a,c,b⟩,x,w,y,?_,?_,?_,l,n,m⟩
  all_goals simp only [Rates.possible,next,Spec.rev,face] at *;omega
theorem portion_rev (r : D.Ready) (hs : s.Valid D.p) : s.rev.portion D.p = s.portion D.p := by
  obtain ⟨⟨a,b,c⟩,x,_,_,_,_,_,l,_⟩ := hs
  simp only [portion,rev,face,r.sym s.a s.c s.b _ a c b l,r.flip s.a s.c s.b s.x a c b x]
theorem fee_rev (r : D.Ready) (hs : s.Valid D.p) : s.rev.fee D.p = s.fee D.p := by
  change s.rev.portion _ + s.next.next.rev.portion _ + s.next.rev.portion _ - _ = _
  rw [portion_rev r hs,portion_rev r hs.rot.rot,portion_rev r hs.rot,fee]
  ring
end Spec

namespace Plan
variable {D : Plan} {r u v : ℝ}
theorem goal.rot (g : D.goal r u v) : D.goal u v r := by
  intro s h
  have t := g s.next.next h.rot.rot
  have e : s.next.next.fee D.p = s.fee D.p := by
    change s.next.next.portion D.p + s.portion D.p + s.next.portion D.p - _ = _
    unfold Spec.fee;ring
  have f : D.score s.next.next r u v = D.score s u v r := by
    simp only [score,Price.F,show s.next.next.next=s from rfl];ring
  rw [e,f] at t;exact t
theorem goal.flip (g : D.goal r u v) (q : D.Ready) : D.goal r v u := by
  intro s h
  have t := g s.rev h.rev
  have f : D.score s.rev r u v = D.score s r v u := by
    have e (i j k : ℝ) : (D.t.c D.L).price.part i j k = (D.t.c D.L).price.part i k j := by
      unfold Price.part
      rw [add_comm (j^2),mul_comm j k]
      split <;> ring
    simp only [score,raw,weight,Spec.rev,Spec.next,Labels.ang,Price.F]
    rw [e r u v,e u v r,e v r u,angle_swap (Jet.dot.v r) (Jet.dot.v u) (Jet.dot.v v),
      angle_swap (Jet.dot.v u) (Jet.dot.v v) (Jet.dot.v r),
      angle_swap (Jet.dot.v v) (Jet.dot.v r) (Jet.dot.v u)]
    ring
  rw [Spec.fee_rev q h,f] at t;exact t

def Sorted (D : Plan) := ∀ r u v, P16.Domain r u v → r ≤ u → u ≤ v → D.goal r u v
theorem sort (q : D.Ready) (g : D.Sorted) (d : P16.Domain r u v) : D.goal r u v := by
  rcases le_total r u with a|a
  · rcases le_total u v with b|b
    · exact g _ _ _ d a b
    rcases le_total r v with c|c
    · exact (g _ _ _ d.rot.swap.rot.rot c b).flip q
    · exact (g _ _ _ d.rot.rot c a).rot
  rcases le_total r v with b|b
  · exact ((g _ _ _ d.swap a b).rot.flip q)
  rcases le_total u v with c|c
  · exact (g _ _ _ d.rot c b).rot.rot
  · exact ((g _ _ _ d.rot.swap c a).flip q).rot
theorem faces (q : D.Ready) (g : D.Sorted) (ok : (D.t.c D.L).price.Valid)
    (base : (D.p.book.plane.base:ℝ) ≤ P16.S*(D.t.c D.L).price.base) :
    Faces D.p.book.plane := by
  refine ⟨_,D.exchange,ok,base,D.reverse,?_⟩
  intro a b c x y w h l m n hl hm hn r u v d
  let s : Spec := ⟨a,b,c,x,y,w,l,m,n⟩
  exact D.covers (sort q g d) s (Spec.valid h hl hm hn)
end Plan
end
end T31.Rims
