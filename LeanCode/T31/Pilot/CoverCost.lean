module
public import T31.Pilot.Cover
public import T31.Pilot.Single
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.CaseGeometry T31.Assembly Packed Packed.Pilot T31.Solve
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

variable {Y : Config} {C : Faceted Y} {t : Tables31} {a : Menu}
    {d : Offer} {dead : List Nat} {p : Charges}

theorem fromCharges (h : a.Entries t d dead) (b : a.Funded p)
    (access : ∀ M, Run.Orient C M → ∀ g : Ground M t, ∀ σ, a.Covers (g.target σ) σ p) :
    StarPrice C t (fun ask => ask d) (fun f => ∀ k∈dead, f k 10000001) := by
  refine ⟨fun i => scaled (p 1 i),fun k v => (a.account t).test k v = true,
    List.all_eq_true.mp h.2,?_⟩
  intro M r g s w u
  constructor
  · intro σ n
    exact initial (render g n b w (access M r g σ))
  · intro T v pin _
    obtain ⟨σ,rfl,q,_⟩ := pin
    exact Tariff.Book.settle h.1 (render g q b w (access M r g σ))

def Menu.Supplied (a : Menu) (C : Faceted Y) (t : Tables31) : Prop :=
  ∃ p, a.Funded p ∧ ∀ M, Run.Orient C M → ∀ g : Ground M t, ∀ σ, a.Covers (g.target σ) σ p

end T31.Search.Surface.Invoice

namespace T31.Solve
open CaseGeometry Assembly Search Search.Surface Search.Packed Search.Packed.Pilot Invoice

def Supplied (i : Nat) (m : Menu) : Prop :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A = i → m.Supplied A (decode i)

theorem funded' {i : Nat} {m : Menu} {d : Offer} {ks : List Nat}
    (entry : m.Entries (decode i) d ks)
    (reads : Supplied i m) :
    OnePrice i d (fun p => ∀ k ∈ ks, p k 10000001) := by
  intro Y A act eq
  obtain ⟨p,b,r⟩ := reads A act eq
  exact fromCharges entry b r

end T31.Solve
end
