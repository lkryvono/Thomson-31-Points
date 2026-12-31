module
public import T31.Pilot.Contain
public import T31.Pilot.Surface
@[expose] public section
namespace T31.Solve
open CaseGeometry Assembly Search Search.Surface Search.Packed Search.Packed.Pilot
variable {Y : Config} {A : Faceted Y} {t : Tables31} {d : Offer}
variable {book : Request → Prop} {ini : P.Entry → Prop}

theorem priceStar (verified : Uses d book) (basis : StarPrice A t (fun ask => ask d) ini) :
    StarPrice A t book ini := by
  obtain ⟨charge,p,fees,ok⟩ := basis
  refine ⟨charge,p,fees,fun M ori g seed fav u => ?_⟩
  obtain ⟨f,s⟩ := ok M ori g seed fav u
  exact ⟨f, verified _ (fun o H => Dictionary.first H.stars s)⟩

theorem priceFace (verified : Uses d book) (basis : FacePrice A t (fun ask => ask d)) :
    FacePrice A t book := by
  intro M ori g seed u
  exact verified _ (fun o H => Dictionary.second H.faces H.rates (basis M ori g seed u))

end T31.Solve
