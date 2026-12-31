module
public import T31.Receipt13

@[expose] public section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open T31 T31.Words T31.Sorted T31.Axes T31.Rims T31.Face T31.CaseGeometry
namespace G16.Production
noncomputable section
open TraceUse
structure Read (b : Radials) (d : Stock) (w : ℕ → Pane.Inputs) (s : Sector)
    (o : Orbit.Offer) (i j : ℕ) : Prop where
  left : Selected b d w s o.u (mat o.J i j)
  right : Selected b d w s o.v (mat o.K i j) ∨
    (o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)

variable {b : Radials} {d : Stock} {w : ℕ → Pane.Inputs}
    {Y : Config} {A : Faceted Y} {P : Plan} {u r : T31.Label}

theorem mix_read (p : Paid b) (h : Accepted d w) (g : Ready31 A)
    {o : Orbit.Offer} {i j : ℕ} (hi : i<48) (hj : j<48)
    (check : o.check = true) (sel : Read b d w (P.face A u r) o i j)
    (eq : (o.a:ℝ) = P.a u r)
    (sp : money (_root_.Speed.G.get o.P i) ≤ P.sp u r) :
    price o.U i j ≤ P.part A u r - P.base u r + requested o.z*(P.face A u r).Δ/3000000 := by
  obtain ⟨m,t⟩ := Orbit.Offer.parts check
  have x := TraceUse.lower p h sel.left
  have l : price o.U i j ≤ Words.fee o.a (P.face A u r).R (requested o.z) (P.face A u r).Δ
      (price (_root_.Speed.G.byRow o.P) i j) := by
    rcases sel.right with y|⟨a,e⟩
    · exact mix_sound m (show 48*i+j<2304 by omega) x (TraceUse.lower p h y)
        (error_of t (small_dev g P u r))
    · have y : money (mat o.K i j) ≤ (P.face A u r).R + Words.slope o.u * (P.face A u r).Δ := by
        rw [a];exact x
      have z : ((o.y:ℝ)-Words.point o.a o.z)*0 ≤ 3000000*o.tax := by simp
      have v := mix_sound m (show 48*i+j<2304 by omega)
        (R:=(P.face A u r).R + Words.slope o.u * (P.face A u r).Δ) (D:=0)
        (by simpa [mat] using x) (by simpa [mat] using y) z
      have r1 : requested o.z = (o.a:ℝ)*Words.slope o.u := by
        unfold Words.point at e
        have q : (100:ℝ)*o.a + o.z = 100000000 + (o.a:ℝ)*o.u := by exact_mod_cast e
        unfold requested Words.slope
        linarith
      rw [← show Words.fee o.a ((P.face A u r).R + Words.slope o.u * (P.face A u r).Δ) (requested o.z)
        0 (price (_root_.Speed.G.byRow o.P) i j) = Words.fee o.a (P.face A u r).R (requested o.z) (P.face A u r).Δ (price (_root_.Speed.G.byRow o.P) i j) from by
          rw [r1]; unfold Words.fee;ring]
      exact v
  rw [matByRow o.P hi hj,eq] at l
  unfold Words.fee at l
  unfold Plan.part
  linarith only [l,sp]

structure Guide (b : Radials) (d : Stock) (w : ℕ → Pane.Inputs) (A : Faceted Y)
    (P : Plan) (i : T31.Label) (q : Orbit.Wheel) (v : ℕ → T31.Label) (x : ℕ → ℕ)
    (opts : ℕ → Words.Path.Choices) : Prop where
  wheel : Rims.Wheel A i v
  length : Assembly.deg A i = q.n+2
  bins : ∀ j<q.n+2, x j<48
  wrap : x (q.n+2) = x 0
  bare : (q.bare:ℝ) ≤ ∑ j ∈ A.neighbors i, P.base i j
  data : ∀ t ∈ opts (x 0), ∀ j<q.n+2,
    let y := v (j+1)
    let o := (q.offer t.1 j).val
    Read b d w (P.face A i y) o (x j) (x (j+1)) ∧ (o.a:ℝ) = P.a i y ∧
      money (_root_.Speed.G.get o.P (x j)) ≤ P.sp i y

theorem credit (p : Paid b) (h : Accepted d w) (g : Ready31 A)
    {q : Orbit.Wheel} {v : ℕ → T31.Label} {x : ℕ → ℕ} {opts : ℕ → Words.Path.Choices}
    (ok : q.check opts = true) (guide : Guide b d w A P u q v x opts)
    {val : ℕ} {low : ℤ} (wage : 10*(val:ℤ)+low ≤ q.score) :
    10*(val:ℝ)+low ≤ P.bill A u := by
  apply Ring.word (q.ring opts low val) (Orbit.Wheel.sound ok wage) g (v:=v) (x:=x)
  refine ⟨guide.wheel,guide.length,guide.bins,guide.wrap,guide.bare,?_⟩
  intro t ht j hj
  change j < q.n+2 at hj
  obtain ⟨sel,e,s⟩ := guide.data t ht j hj
  change price (q.offer t.1 j).val.U (x j) (x (j+1)) ≤
    P.part A u (v (j+1)) - P.base u (v (j+1)) + requested (q.Z t.1)*(P.face A u (v (j+1))).Δ/3000000
  rw [← Orbit.Wheel.aligned_at ok (guide.bins 0 (by omega)) ht hj]
  apply mix_read p h g (guide.bins j hj) _ (q.offer t.1 j).property sel e s
  by_cases a : j+1=q.n+2
  · rw [a,guide.wrap]
    exact guide.bins 0 (by omega)
  · exact guide.bins _ (by omega)
end
end G16.Production

-- The local theorem audit includes private lemmas.
