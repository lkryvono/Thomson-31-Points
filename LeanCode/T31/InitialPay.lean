module
public import T31.Weighted
public import T31.Cashed13
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.CaseGeometry T31.Assembly Packed Packed.Pilot T31.Solve G16.Production
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {Y : Config} {C : Faceted Y} {t : Tables31} {a : Menu} {xs : Registry}
    {d : Offer} {dead : List Nat}

def Menu.Given (a : Menu) (C : Faceted Y) (xs : Registry) (t : Tables31) :=
  ∃ p : Charges,
    (∀ l, 0<l → l<4 → 0<a.B l ∧ Available C xs (p l) (a.B l)) ∧
    ∀ M, Run.Orient C M → ∀ g : Ground M t, ∀ σ, a.Covers (g.target σ) σ p

def Menu.Entries (a : Menu) (t : Tables31) (d : Offer) (dead : List Nat) :=
  (a.account t).check (size d.nstars) (data d.stars) = true ∧
  dead.all (fun k => (a.account t).test k 10000001) = true

theorem allBills (h : a.Entries t d dead) (act : Actual C) (ok : Backed xs)
    (fold : ∃ r u, (Fold31.scheme r u).Valid)
    (source : a.Given C xs t) :
    StarPrice C t (fun ask => ask d) (fun f => ∀ k∈dead, f k 10000001) := by
  obtain ⟨p,inputs,reads⟩ := source
  have b : a.Funded p := by
    intro l hl m
    obtain ⟨pos,route⟩ := inputs l hl m
    refine ⟨pos,?_⟩
    rcases route with ⟨c,hc,e,v,⟨q⟩⟩|⟨s,_,e,v,q⟩
    · exact_mod_cast ((ok c hc).limit act.ready act.minimal act.max act.eight e q).trans_eq v
    · exact_mod_cast (Slip.Folded.limit act.ready act.minimal act.bounds act.max act.eight e s.2 fold q).trans_eq v
  refine ⟨fun i => scaled (p 1 i),fun k v => (a.account t).test k v = true,
    List.all_eq_true.mp h.2,?_⟩
  intro M r g s w u
  constructor
  · intro σ n
    exact initial (render g n b w (reads M r g σ))
  · intro T v pin _
    obtain ⟨σ,rfl,q,_⟩ := pin
    exact Tariff.Book.settle h.1 (render g q b w (reads M r g σ))
end T31.Search.Surface.Invoice
end
