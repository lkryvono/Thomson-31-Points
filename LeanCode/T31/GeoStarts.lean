module
meta import T31Reader
public import T31.R6.ActualRun
public import T31.GeoDead

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Assembly.Run
open CaseGeometry Search Search.Surface Search.Packed
noncomputable section

def Header (j : Job) (r : Row) : Prop :=
  if j.n=0 then rawRow j.data.root=r else ∃ i, i<j.n ∧ fanRow j.n j.data.root i=r

theorem Header.use {j : Job} {r : Row} {t : Tables31} {Ω : Family}
    (h : Header j r) (m : Models t Ω r) : j.covers t Ω := by
  unfold Job.covers
  unfold Header at h
  split_ifs at * with z
  · rwa [h]
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi,e.symm ▸ m⟩

abbrev Ledger := ℕ → P.Entry

-- This is purely a finite list obligation at a fixed class.
def Launch (t : Tables31) (j : Set Job) (p : P.Entry) :=
  ∀ w ∈ rootList t (center t), fired t (center t) w p ∨
    ∃ b ∈ j, Header b (fanHeader (center t) w)

variable (s : Plan) (profile : ℕ → Plan) (jobs : Registry) (p : Ledger)
def Entries := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
  Launch (classOf A.atlas) (jobs (Census.index A)) (p (Census.index A))

def WeightedStars := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
  let t := classOf A.atlas
  let c := Census.index A
  ∃ charge : Label → ℕ, ∀ M, Orient A M → ∀ g : Ground M t, ∀ seed,
    Favorable M (center t) charge seed → ∀ u σ, Numbered M seed (center t) σ u →
    let allows := Star.allows t (g.target σ)
    Priced A (allows,p c) ∧ ∀ j ∈ jobs c, Priced A (allows,Star.published j.size j.data)

theorem certified {Y : Config} {A : Faceted Y} (a : Actual A) {k : P.PartialKey} {z : P.Entry}
    (p : Priced A (k,z)) : P.PriceOK k z := by
  rcases p with h|h|h
  · exact h
  · exact Redis.Data.price_ok a.ready h
  · exact FP.Tags.price_ok a.ready a.bounds a.minimal h

theorem closePinned {Y : Config} {A : Faceted Y} {M : Hull27.Atlas} (g : Ground M (classOf A.atlas))
    (a : Actual A) (j : Job) (seed : Label) (u : ℕ → Label) (pass : j.pass (classOf A.atlas))
    (prices : ∀ σ, Numbered M seed (center (classOf A.atlas)) σ u →
      Priced A (Star.allows (classOf A.atlas) (g.target σ),Star.published j.size j.data))
    (fold : Star.Cleared (classOf A.atlas) (Realizes g seed) (j.state (classOf A.atlas))) :
    ¬ j.covers (classOf A.atlas) (Pinned g seed (center (classOf A.atlas)) u) := by
  let t := classOf A.atlas
  let Ω := Pinned g seed (center t) u
  have good : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T j.size j.data := by
    rintro T v ⟨σ,rfl,q,_⟩ _
    exact ⟨rotation g σ,certified a (prices σ q)⟩
  have cleared : Star.Cleared t Ω (j.state t) :=
    fun r T v seen q => fold r T v seen (unpin q)
  obtain ⟨head,ok⟩ := pass
  unfold Job.covers
  by_cases z : j.n=0
  · rw [if_pos z]
    rw [Job.state,if_pos z] at ok cleared
    exact Star.searchExclusion (g.pinned seed _ _) good head ok cleared
  rw [if_neg z]
  rw [Job.state,if_neg z] at ok cleared
  rintro ⟨i,hi,h⟩
  exact Star.forestExclusion (g.pinned seed _ _) good head ok cleared hi h

theorem weightedBranches (starts : Entries jobs p) (trace : Trace jobs)
    (stars : WeightedStars jobs p) (folds : Folds s profile jobs) : Branches s profile := by
  intro Y A a live _ tables _
  change Here A s
  by_contra no
  obtain ⟨charge,prices⟩ := stars A a live
  obtain ⟨seed,M,u,ori,cheap,mem,g,root⟩ := favorableWheel a.ready a.max a.eight charge
  have usePrices := prices M ori g seed cheap u
  rcases starts A a live _ mem with dead|⟨j,hj,h⟩
  · obtain ⟨_,_,⟨σ,_,q,_⟩,_⟩ := root
    exact q.notFired g (certified a (usePrices σ q).1) dead
  exact closePinned g a j seed u (trace A a live j hj)
    (fun σ q => (usePrices σ q).2 j hj) (folds A a live tables no j hj M ori g seed) (h.use root)

end
end T31.Assembly.Run
