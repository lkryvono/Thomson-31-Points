module
public import T31.Endpoint4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert CaseGeometry
noncomputable section

variable {q : B4.Pack} {Y : Config} {A : Faceted Y}
theorem energy_of_tests (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (test : Lane.FaceTests q Y) (box : Box Y q.r.d) (ok : B4.check q = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y :=
  check_energy hg code pt (Lane.cell_rule ok test) box ok

theorem single_receipt {J : Type} {db : J → Ball.Spec} {d : Thomson31.Parameters}
    (hd : Thomson31.IsReference d) (hk : ∀ i, Ball.Cert.Family (db i)) (b : Ball.Receipt J)
    (pass : Ball.checkReceipt db b = true) (windows : b.bounds = Ball.Cert.Packed.windows q.r.d.W)
    (values : (b.ts.map (·.value Y)).sum = ball q.r.d Y)
    (reference : (b.margin:ℝ)/10^11 + Thomson31.E (Thomson31.X d) ≤ cap)
    (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d))
    (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A) (box : Box Y q.r.d)
    (test : Lane.FaceTests q Y) (ok : B4.check q = true) :
    Thomson31.Congruent Y (Thomson31.X d) := by
  obtain ⟨a,r⟩ := assembled hg code box ⟨Lane.radial hg code.graph pt (start_top ok) Lane.shared,
    localCheck ok (Lane.cell_rule ok test)⟩ ok
  exact exclude5 hd hk b pass windows values reference hy sy le hg code.graph box ok r

end
end T31.One
