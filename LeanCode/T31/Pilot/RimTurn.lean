module
public import T31.Pilot.CoverCost
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset Packed Packed.Star
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000

/-- An orientation and origin of the link of i. The two turn equations refer
    to the original atlas even when the link is read backwards. -/
structure Tour {Y : Config} (A : Faceted Y) (i : T31.Label) (r : Bool)
    (v : Nat → T31.Label) : Prop where
  edge : ∀ t, A.Edge i (v t)
  next : ∀ t, turn A i r (v t) = v (t+1)
  back : ∀ t, turn A i (!r) (v (t+1)) = v t
  wrap : ∀ t, v (t % deg A i) = v t
  entire : (range (deg A i)).image v = A.neighbors i

variable {Y : Config} {A : Faceted Y} {i : T31.Label} {v u : Nat → T31.Label}
    {r : Bool}

theorem Tour.inj (h : Tour A i r v) : Set.InjOn v ↑(range (deg A i)) := by
  apply card_image_iff.mp
  rw [h.entire,card_range]
  rfl

theorem Tour.sum (h : Tour A i r v) (f : T31.Label → ℝ) :
    ∑ j ∈ A.neighbors i, f j = ∑ n ∈ range (deg A i), f (v n) := by
  rw [← h.entire,sum_image h.inj]

theorem Tour.ofWheel (w : Wheel A i v) : Tour A i false v :=
  ⟨w.edge,w.next,w.back,w.wrap,w.entire⟩

theorem Tour.surj (w : Tour A i r v) {j : T31.Label} (adj : A.Edge i j) :
    ∃ k < deg A i, v k = j := by
  have b := (A.neighbor_iff ..).mpr adj
  rw [←w.entire] at b
  obtain ⟨k,c,e⟩ := mem_image.mp b
  exact ⟨_,mem_range.mp c,e⟩

theorem Tour.cycle (w : Tour A i r v) (start : Nat) (rev : Bool)
    (g : Nat → T31.Label)
    (base : v start = g 0)
    (step : ∀ j, j+1 < deg A i → turn A i rev (g j)=g (j+1)) :
    let n := deg A i
    ∃ back : Bool, ∀ j<n,
      g j = v ((start+(bif back then n-j else j))%n) := by
  dsimp only
  by_cases e : rev=r
  · subst rev
    refine ⟨false,?_⟩
    intro j hj
    rw [w.wrap]
    simp only [cond_false]
    induction j with
    | zero => exact base.symm
    | succ j ih =>
      rw [←step j hj,ih (Nat.lt_of_succ_lt hj),w.next,Nat.add_assoc]
  · have eq : rev=(!r) := by cases r <;> cases rev <;> simp_all
    subst rev
    refine ⟨true,?_⟩
    intro j hj
    simp only [cond_true,w.wrap]
    induction j with
    | zero =>
      rw [Nat.sub_zero,←base,←w.wrap (start+deg A i),Nat.add_mod_right,w.wrap]
    | succ j ih =>
      rw [←step j hj,ih (Nat.lt_of_succ_lt hj)]
      rw [show start+(deg A i-j)=start+(deg A i-(j+1))+1 by omega,w.back]

/-- Every legal numbered cyclic order reads an offset and a direction
    of this particular physical tour, independently of the atlas flag. -/
theorem Tour.rotation {t : Tables31} {M : Hull27.Atlas} {σ : Chart}
    {c : Nat} {b : Nat → Nat} (o : Run.Orient A M) (g : Ground M t)
    (cy : Cyclic (g.target σ) c b) (w : Tour A (pt σ c) r v) :
    let n := deg A (pt σ c)
    ∃ k<n, ∃ rev : Bool, ∀ j<n,
      pt σ (b j) = v ((k+(bif rev then n-j else j))%n) := by
  let n := deg A (pt σ c)
  have dn : (g.target σ).deg c=n := chartDeg o g _ _
  have hn : 0<n := by
    have := g.sphere.degree (pt σ c)
    change 4≤(g.target σ).deg c at this
    omega
  have e := (cy.1.onRim (show 0<(g.target σ).deg c by omega)).2.2
  have a : A.Edge (pt σ c) (pt σ (b 0)) := by
    rcases o with rfl|rfl <;> exact e
  obtain ⟨k,lk,start⟩ := w.surj a
  obtain ⟨_,f,path⟩ := cy
  obtain ⟨d,q⟩ := turnAt o g σ c f
  refine ⟨k,lk,w.cycle k d (fun j => pt σ (b j)) start ?_⟩
  intro j hj
  have js : j+1 < (g.target σ).deg c := dn.symm ▸ hj
  have step := path j (Nat.lt_of_succ_lt js)
  rw [Nat.mod_eq_of_lt js] at step
  exact (q _).symm.trans (congrArg (pt σ) step)

end T31.Search.Surface.Invoice
end
