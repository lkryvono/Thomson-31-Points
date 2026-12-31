module
public import T31.Pilot.Single
@[expose] public section
noncomputable section
namespace T31.Solve
open CaseGeometry Assembly Search Search.Surface Search.Packed Search.Packed.Pilot
set_option Elab.async false
set_option maxHeartbeats 1300000

private theorem sumZero (cs : List Nat) (f : Nat → Nat) (h : ∀ c ∈ cs, f c=0) :
    (cs.map f).sum=0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,h c (by simp),ih]
    · exact fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem oneZero {i : Nat} {d : Offer} {ks : List Nat}
    (empty : ks=[]) (count : d.nstars=1) (word : d.stars=9223372036854775808) :
    OnePrice i d (fun p => ∀ k ∈ ks, p k 10000001) := by
  subst ks
  intro Y A act eq
  refine ⟨fun _ => 0,fun _ f => f=0,by simp,?_⟩
  intro M r g s w u
  constructor
  · intro σ hσ lane hl cs nod small q f pay
    rw [sumZero cs f (fun c h => (pay c h).2)]
    decide
  · intro T v pin proper lane hl cs nod small q f pay
    suffices ∀ c ∈ cs, f c = 0 by rw [sumZero cs f this]; decide
    intro c hc
    obtain ⟨j,hj,_,_,fee⟩ := (pay c hc).2
    change j < d.nstars at hj
    rw [count] at hj
    have e : j=0 := by omega
    subst j
    rw [←fee,word]
    decide +kernel
end T31.Solve
end
