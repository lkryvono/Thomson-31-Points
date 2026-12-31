module
public import T31.Pilot.Gather
@[expose] public section
namespace T31.Search.Packed.Pilot
structure Supports (d o : Offer) : Prop where
  stars : Dictionary.Sub 64 o.stars o.nstars d.stars d.nstars
  faces : Dictionary.Sub 40 o.faces o.nfaces d.faces d.nfaces
  rates : o.cost = d.cost

def Uses (d : Offer) (book : Request → Prop) : Prop :=
  ∀ ask : Request, (∀ o, Supports d o → ask o) → book ask
end T31.Search.Packed.Pilot
