module
public import T31.Symmetry13
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {Y : Config} {A : Faceted Y} {P : Words.Plan} {u r : T31.Label}
    {d : Palette} {roof : Shelf} {b : Radials} {stock : Stock}
    {q : Orbit.Wheel} {v : ℕ → T31.Label} {rev : Bool}

theorem mix (g : Ready31 A) {o : Orbit.Offer} {i j : ℕ}
    (hi : i<48) (hj : j<48) (check : o.check = true)
    (x : money (mat o.J i j) ≤ (P.face A u r).R + Words.slope o.u * (P.face A u r).Δ)
    (right : money (mat o.K i j) ≤ (P.face A u r).R + Words.slope o.v * (P.face A u r).Δ ∨
      o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)
    (eq : (o.a:ℝ) = P.a u r) {pay : ℝ} (sp : money (_root_.Speed.G.get o.P i) ≤ pay) :
    price o.U i j ≤ P.part A u r - P.base u r - P.sp u r +
      requested o.z*(P.face A u r).Δ/3000000 + pay := by
  obtain ⟨m,t⟩ := Orbit.Offer.parts check
  have l : price o.U i j ≤ Words.fee o.a (P.face A u r).R (requested o.z) (P.face A u r).Δ
      (price (_root_.Speed.G.byRow o.P) i j) := by
    rcases right with y|⟨a,e⟩
    · exact mix_sound m (show 48*i+j<2304 by omega) x y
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

theorem payStep (h : Schedule d A P u q v rev)
    (s : Sectors d roof b stock) (hb : Paid b) (hs : Sound stock)
    (act : Actual A) (e : P.p = (b.T.c b.L).price)
    (tour : Tour A u v rev) (a i : ℕ) (hi : i<q.n+2) :
    let o := (q.offer a i).val
    let x := fun j => d.bin (chord Y u (v j))
    let y := start v rev i
    price o.U (x i) (x (i+1)) ≤ P.part A u y - P.base u y - P.sp u y +
      requested o.z*(P.face A u y).Δ/3000000 + P.sp u (v i) := by
  obtain ⟨l,r,c,w⟩ := h.data a i hi
  exact mix act.ready (s.small _) (s.small _) (q.offer a i).property
    (s.get hb hs act P e tour i _ _ l)
    (r.imp_left (fun f => s.get hb hs act P e tour i _ _ f)) c w

theorem credit (h : Schedule d A P u q v rev)
    (s : Sectors d roof b stock) (hb : Paid b) (hs : Sound stock)
    (act : Actual A) (e : P.p = (b.T.c b.L).price)
    (tour : Tour A u v rev)
    {opts : ℕ → Words.Path.Choices} (ok : q.check opts = true)
    {val : ℕ} {low : ℤ} (wage : 10*(val:ℤ)+low ≤ q.score) :
    10*(val:ℝ)+low ≤ P.bill A u := by
  let x := fun j => d.bin (chord Y u (v j))
  have bins : ∀ j<q.n+2, x j<48 := fun _ _ => s.small _
  have wrap : x (q.n+2)=x 0 := by unfold x;rw [←h.length,tour.wrap]
  have z := Orbit.Wheel.sound ok wage
  simp only [Ring.check,Ring.fits,Orbit.Wheel.ring,Bool.and_eq_true,List.all_eq_true,
    List.mem_range] at z
  obtain ⟨t,ht,bound⟩ := Words.Path.row z.1.1 bins wrap
    (fun j hj k hk i hi => small_of (z.1.2 j hj k hk i hi))
  let pay (y : T31.Label) := P.part A u y - P.base u y - P.sp u y +
    requested (q.Z t.1)*(P.face A u y).Δ/3000000
  have step (i : ℕ) (hi : i ∈ range (q.n+2)) :
      price (q.M t.1 i) (x i) (x (i+1)) ≤ pay (start v rev i) + P.sp u (v i) := by
    have r := payStep h s hb hs act e tour t.1 i (mem_range.mp hi)
    dsimp only at r
    rw [Orbit.Wheel.aligned_at ok (bins 0 (by omega)) ht (mem_range.mp hi)] at r
    exact r
  have f : money q.V ≤ (∑ y ∈ A.neighbors u, pay y) + ∑ y ∈ A.neighbors u, P.sp u y := by
    rw [tour.faceSum,tour.spokeSum,h.length,←sum_add_distrib]
    exact bound.trans (sum_le_sum step)
  unfold pay at f
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_div,←mul_sum,
    P.delta act.ready,mul_zero,zero_div,add_zero] at f
  have a : 10*(val:ℝ)+low ≤ q.bare+(q.V:ℝ)-_root_.Speed.G.H := by exact_mod_cast (of_decide_eq_true z.2)
  unfold money at f
  unfold Plan.bill
  linarith only [f,a,h.bare]
end G16.Bridge
end
