module
public import T31.Payment8
public import T31.AllRoutes8

/-!
# The end points of the search lie in the boxes

If the search leaves the hull of a minimizer, then its edge lengths lie in one of the boxes of `roster8`.
`settled8` concludes that the minimizer is the configuration of the theorem, provided that no box contains
another minimizer.
-/

@[expose] public section
namespace T31.Assembly.Production
open CaseGeometry Thomson31 T31.NetPaid
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def endPlan8 (p : Plan) : Plan := {p with ends := {c | c ∈ roster8.map Prod.fst}}
def Payments8 : Prop := ∀ p ∈ roster8, ∀ z ∈ p.2, Pay8 z
theorem settled8 (p : Plan) (paid : Payments8) : Settled (endPlan8 p) := by
  intro d hd Y A a σ c h real
  change c ∈ roster8.map Prod.fst at h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨e,b,v,ts,root,proof⟩ := routes8 u hu
  change One.labelsFit u.1 e b = true at root
  obtain ⟨z,hz,ρ,shape,inside⟩ := One.to_stamp a.ready real root proof
  obtain ⟨B,m⟩ := renumber ρ A a.minimal a.ready
  have move : One.Relabel A ρ B := by
    intro i j k face
    exact (m.tiles _).mpr (by simpa using face)
  exact original hd a.minimal ρ (fun hy => paid u hu z hz hd A B hy m.ready move shape inside)
end
end T31.Assembly.Production
