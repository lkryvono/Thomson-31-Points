module
public import T31.Pilot.Pay
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Pilot
open Wild Relay
noncomputable section

abbrev Job := Nat × Nat × Nat
abbrev Request := Offer → Prop

def Refuted (t : Tables31) (Ω : Family) (root : Nat) : Prop := ¬Models t Ω (rawRow root)
def Outside (Ω : Family) (j : Job) := ∀ T v, Ω T v → QSub (dead j.1) j.2.1 j.2.2 T → False

def P13 (t : Tables31) (Ω : Family) (o : Offer) :=
  ∀ T v, Ω T v → Proper T t v → Star.PriceOK t T (size o.nstars) (data o.stars)
def P16 (t : Tables31) (Ω : Family) (o : Offer) :=
  ∀ T v, Ω T v → Proper T t v → TableOK t T o.cost o.faces o.nfaces
def Turning (t : Tables31) (Ω : Family) :=
  ∀ T v, Ω T v → Proper T t v → Star.Rotation T

variable {t : Tables31} {Ω : Family} {q : Prop} {e : Ticket} {l : List Ticket}
  {cuts code k x : Nat} {o : Offer}

theorem checked (h : Proved t o) (atlas : Atlas t Ω) (r : Turning t Ω)
    (s : P13 t Ω o) (f : P16 t Ω o)
    (links : ∀ a∈o.exits, discharge t Ω o.cuts o.code a) :
    Refuted t Ω o.root :=
  h atlas (fun T v p g => ⟨r T v p g,s T v p g,f T v p g⟩) links

theorem child (h : x≠0) (p : Refuted t Ω x) :
    discharge t Ω cuts code (k,x) := by
  simp only [discharge,if_neg h]
  exact p
theorem terminal (p : Outside Ω (cuts,code,k)) :
    discharge t Ω cuts code (k,0) := by
  simp only [discharge]
  exact p

theorem push {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (h : P x) (t : ∀ y∈xs, P y) : ∀ y∈x::xs, P y := by
  intro y m
  rcases List.mem_cons.mp m with rfl|u
  · exact h
  · exact t y u

theorem empty {α : Type} {P : α → Prop} : ∀ y∈([] : List α), P y := by
  intro y h
  contradiction

def Fired (t : Tables31) (n key : Nat) (p : P.Entry) :=
  ∃ l f g fee, l<4 ∧ f≤1 ∧ g≤1 ∧ 10000000<fee ∧
    p (Star.keyCode t l 0 n f g key) fee
def Covers (t : Tables31) (Ω : Family) (n : Nat) (p : P.Entry) (e : Ticket) :=
  Fired t n e.1 p ∨ Refuted t Ω e.2
def All (t : Tables31) (Ω : Family) (n : Nat) (p : P.Entry) (rows : List Ticket) :=
  ∀ e∈rows, Covers t Ω n p e

theorem branch {n : Nat} {p : P.Entry} (u : Refuted t Ω x) :
    Covers t Ω n p (k,x) := .inr u

theorem burn {n : Nat} {p : P.Entry} {a b c fee : Nat} (ha : a<4) (hb : b≤1) (hc : c≤1)
    (hf : 10000000<fee) (z : p (Star.keyCode t a 0 n b c k) fee) :
    Covers t Ω n p (k,x) := .inl ⟨_,_,_,_,ha,hb,hc,hf,z⟩

end
end T31.Search.Packed.Pilot
