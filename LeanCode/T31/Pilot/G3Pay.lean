module
public import T31.Pilot.G3
public import T31.FinalA

/-!
# Prices of the stars in one class

`price` derives the prices of the stars in the class with the number `i` from the fees, and `census`
derives which classes are possible (`Counts`). Both use the statements of `T31.Goals`.
-/

@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 T31.Search.Surface.Invoice T31.Search.Packed.Pilot T31.Solve
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {D : Catalog} {xs : Registry} {i : Nat} {m : Menu}
    {d : Offer} {ks : List Nat}

theorem fromLoaded (entries : m.Entries (decode i) d ks)
    (access : ∀ {Y : Config} (A : Faceted Y), Actual A → index A=i →
      Loaded A m (decode i)) :
    OnePrice i d (fun p => ∀ k∈ks, p k 10000001) :=
  funded' entries access

theorem price (entries : m.Entries (decode i) d ks)
    (bridge : SearchGoal) (geometry : Geometry D xs) (pos : Positive D xs i m)
    (bank : Backed xs) :
    OnePrice i d (fun p => ∀ k∈ks, p k 10000001) :=
  fromLoaded entries (fun A h ei =>
    bridge D xs i m tours covers geometry pos bank G16.ProdA.delivered A h ei _)

theorem census (bridge : CountsGoal) (geometry : Geometry D xs)
    (neg : Negative D xs) (bank : Backed xs)
    (line : LineUp (xs.map Contract.s)) : Counts :=
  bridge D xs tours geometry neg bank line

end G16.Bridge
end
