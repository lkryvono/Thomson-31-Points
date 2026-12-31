module
public import T31.R5.Receipt
public import T31.Sum4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T31.One
open Finset CaseGeometry Cert
open scoped RealInnerProductSpace
noncomputable section
variable {q : B4.Pack} {Y : Config} {A : Faceted Y} {a : Accounts}
theorem exclude5 {J : Type} {db : J → Ball.Spec} {d : Thomson31.Parameters}
    (hd : Thomson31.IsReference d) (hk : ∀ i, Ball.Cert.Family (db i)) (b : Ball.Receipt J)
    (pass : Ball.checkReceipt db b = true) (windows : b.bounds = Ball.Cert.Packed.windows q.r.d.W)
    (values : (b.ts.map (·.value Y)).sum = ball q.r.d Y)
    (reference : (b.margin:ℝ)/10^11 + Thomson31.E (Thomson31.X d) ≤ cap)
    (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d))
    (hg : Ready31 A) (code : Matches A q.r.d) (box : Box Y q.r.d)
    (ok : B4.check q = true) (r : LocalRules q A a) :
    Thomson31.Congruent Y (Thomson31.X d) := by
  apply Ball.Cert.receipt_sound hd hk b pass hy sy le
  · rw [windows]
    exact guard_sound hg (start_top ok) code box
  have t := lower hg code ok r
  rw [public_energy] at t
  rw [values]
  linarith only [t,reference]
end
end T31.One
