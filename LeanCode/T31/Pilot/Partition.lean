module
public import T31.Pilot.Join
@[expose] public section
noncomputable section
namespace T31.Search.Packed.Pilot
open Wild Relay
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def inner : List Ticket → List Nat
  | [] => []
  | e::l => if e.2=0 then inner l else e.2 :: inner l
def outer : List Ticket → List Nat
  | [] => []
  | e::l => if e.2=0 then e.1 :: outer l else outer l

variable {t : Tables31} {Ω : Family} {cuts code : Nat} {o : Offer}

theorem separated {l : List Ticket}
    (inside : ∀ x∈inner l, Refuted t Ω x)
    (ends : ∀ k∈outer l, Outside Ω (cuts,code,k)) :
    ∀ e∈l, discharge t Ω cuts code e := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [inner] at inside
    rw [outer] at ends
    by_cases h : e.2=0
    · rw [if_pos h] at inside ends
      apply push _ (ih inside (fun k a => ends k (List.mem_cons_of_mem _ a)))
      rw [discharge,if_pos h]
      exact ends e.1 (List.mem_cons_self ..)
    · rw [if_neg h] at inside ends
      apply push _ (ih (fun k a => inside k (List.mem_cons_of_mem _ a)) ends)
      rw [discharge,if_neg h]
      exact inside e.2 (List.mem_cons_self ..)

theorem bind {l r : List Nat} (h : Proved t o) (atlas : Atlas t Ω) (rot : Turning t Ω)
    (s : P13 t Ω o) (f : P16 t Ω o)
    (eq : inner o.exits=l ∧ outer o.exits=r)
    (u : ∀ x∈l, Refuted t Ω x)
    (v : ∀ k∈r, Outside Ω (o.cuts,o.code,k)) : Refuted t Ω o.root :=
  checked h atlas rot s f (separated (by rw [eq.1];exact u) (by rw [eq.2];exact v))
end T31.Search.Packed.Pilot
end
