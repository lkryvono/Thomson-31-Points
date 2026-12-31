module
public import T31.Goals
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
theorem part_symm (p : Price) (x y z : ℝ) : p.part x y z = p.part x z y := by
  unfold Price.part
  rw [add_comm (y^2) (z^2),mul_comm y z,show x^2-y^2-z^2=x^2-z^2-y^2 by ring]
theorem price_symm (p : Price) (x y z : ℝ) : p.F x z y = p.F x y z := by
  unfold Price.F
  rw [part_symm p x z y,part_symm p z y x,part_symm p y x z]
  ring
theorem angle_symm (x y z : ℝ) : Words.α x y z=Words.α x z y := by
  unfold Words.α CaseGeometry.angle
  rw [mul_comm (Jet.dot.v y) (Jet.dot.v z),mul_comm (1-Jet.dot.v y ^ 2) (1-Jet.dot.v z ^ 2)]
theorem bill_symm (a : Charge) (x y z : ℝ) : a.bill x y z = a.bill x z y := by
  simp only [Charge.bill,angle_symm x y z]
@[simp] theorem swap_R (s : Sector) : (swap s).R=s.R := by
  simp only [Sector.R,swap,price_symm _ s.r s.u s.v,
    bill_symm _ s.r s.v s.u,bill_symm _ s.v s.u s.r,bill_symm _ s.u s.r s.v]
  ring
@[simp] theorem swap_D (s : Sector) : (swap s).Δ=s.Δ := by
  simp only [Sector.Δ,swap,angle_symm s.r s.v s.u]
@[simp] theorem orient_R (s : Sector) (r : Bool) : (orient s r).R=s.R := by cases r <;> simp [orient]
@[simp] theorem orient_D (s : Sector) (r : Bool) : (orient s r).Δ=s.Δ := by cases r <;> simp [orient]

variable {Y : Config} {A : Faceted Y} {i : T31.Label} {v : ℕ → T31.Label} {rev : Bool}
    {d : Palette} {m : Shelf} {b : Radials} {w : Stock}
theorem Tour.first (g : Tour A i v rev) (h : ℕ) : A.Edge i (start v rev h) := by
  cases rev <;> exact g.edge _
theorem Tour.axes (g : Tour A i v rev) (P : Words.Plan) (h : ℕ) :
    let s := orient (P.face A i (start v rev h)) rev
    s.v = chord Y i (v h) ∧ s.u = chord Y i (v (h+1)) := by
  dsimp only [Plan.face]
  rw [g.face]
  cases rev <;> simp [start,finish,orient,swap,Plan.atTri,chord,norm_sub_rev]

theorem Sectors.get (hv : Sectors d m b w) (hb : Paid b) (hs : Sound w)
    (act : Actual A) (P : Words.Plan) (e : P.p = (b.T.c b.L).price)
    (tour : Tour A i v rev) (h z J : ℕ)
    (call : Call d (orient (P.face A i (start v rev h)) rev) z J) :
    money (mat J (d.bin (chord Y i (v h))) (d.bin (chord Y i (v (h+1))))) ≤
      (P.face A i (start v rev h)).R + Words.slope z*(P.face A i (start v rev h)).Δ := by
  have a := hv.locate A act P e i _ (tour.first h) rev z J call
  obtain ⟨l,r⟩ := tour.axes P h
  rw [l,r] at a
  rcases a with a|a
  · obtain ⟨u,ok⟩ := available hs
    simpa only [orient_R,orient_D] using TraceUse.lower hb ok (fixed hv.valid a u)
  · obtain ⟨u,ok⟩ := available hs
    simpa only [swap_R,swap_D,orient_R,orient_D] using TraceUse.lower hb ok (fixed hv.valid a u)
end G16.Bridge
end
