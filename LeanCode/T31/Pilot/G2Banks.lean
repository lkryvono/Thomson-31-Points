module
public import T31.Signs
public import T31.Signed31
public import T31.BridgeLimit
@[expose] public section
noncomputable section
namespace G16.Bridge.Check
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open T31.Search.Surface.Invoice Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

theorem signedOrder : Signed31.roll.map Contract.s =
    Receipt31.main ++ Receipt31.sw ++ Receipt31.unshifted := by
  simp only [Signed31.roll,List.map_append,Signed31.mainOrder,Signed31.swOrder,
    Signed31.unshiftedOrder]

theorem trustMain {D : Catalog} (g : Geometry D Signed31.roll) :
    Geometry D Signed31.mainBook := by
  intro c hc
  exact g c (List.mem_append_left _ (List.mem_append_left _ hc))

end G16.Bridge.Check
end
