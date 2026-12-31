module
public import T31.Symmetry13
public import T31.LaneSupport
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.One.Lane
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
structure Physical (s : Sector) : Prop where
  x : 0.519 < s.r ∧ s.r < 1.0623
  y : 0.519 < s.u ∧ s.u < 1.0623
  z : 0.519 < s.v ∧ s.v < 1.0623
  short : s.r < 0.850 ∨ s.u < 0.850 ∨ s.v < 0.850
  height : 0 ≤ slack s.r s.u s.v
theorem slack_symm (x y z : ℝ) : slack x z y = slack x y z := by
  unfold slack gram Face.Δ
  ring
theorem Physical.perm {s : Sector} (g : Physical s) : Physical (swap s) :=
  ⟨g.x,g.z,g.y,g.short.imp_right Or.symm,(slack_symm s.r s.u s.v).symm ▸ g.height⟩
variable {Y : Config} {A : Faceted Y} {i j : T31.Label}
theorem at_face (act : Actual A) (P : Words.Plan) (e : A.Edge i j) :
    Physical (P.face A i j) := by
  have t := Rims.triangle_step act.ready e
  have tile := act.ready.geo.facial (triangle_in_faces A.mask_sym t)
  have f {a b : T31.Label} (u : A.Edge a b) :
      0.519 < chord Y a b ∧ chord Y a b < 1.0623 :=
    ⟨act.ready.geo.sep _ _ u.ne,act.ready.geo.short _ _ u⟩
  have sh := act.ready.short _ _ _ tile
  exact ⟨f t.2.2.2.2.1,f t.2.2.2.2.2,f e,by
    rcases sh with a|b|c
    · exact .inr (.inr a)
    · exact .inl b
    · exact .inr (.inl c),
    (support_det (Labels.tile_domain act.ready.geo act.bounds tile)).1⟩
theorem physical (act : Actual A) (P : Words.Plan) (e : A.Edge i j) (r : Bool) :
    Physical (orient (P.face A i j) r) := by
  cases r
  · exact at_face act P e
  · exact (at_face act P e).perm
end G16.Bridge
end
