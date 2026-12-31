module
public import T31.Notices
public import T31.Translate
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
open Markets Card Orbit

theorem also {a b : Registry} (x : Noted catalog31 a) (y : Noted catalog31 b) :
    Noted catalog31 (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with u|u
  · exact x c u
  · exact y c u

theorem notice (c : Contract) (d : Scheme)
    (shape : catalog31 c = d.palette) (law : d.Sound)
    (price : (table c.s.val.key).p = (c.b.T.c c.b.L).price)
    (a : Seating d c.pool c.paths 0 c.pool.size) : Noted catalog31 [c] := by
  intro m hm
  rw [List.mem_singleton] at hm
  subst m
  exact ⟨d,shape,law,price,a⟩

end G16.Bridge
end
