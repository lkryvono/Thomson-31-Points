module
public import T31.R6.Ledger
public import T31.GeoLaw
public import T31.StarExclusion

@[expose] public section

/-! The searcher's scalar price condition depends on the chart of the target.
This variant requests just the prices for that physical hull and chart.
The remaining input quantifies over both orientations of the root. -/
namespace T31.Assembly.Run
open CaseGeometry Search Search.Surface Search.Packed
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
structure Job where
  size : Size31
  data : Data31
  n : ℕ
namespace Job
variable (j : Job)
def state (t : Tables31) : Run31 :=
  if j.n=0 then levels31 t j.data j.size.levels else fanEnd j.n t j.size j.data
def pass (t : Tables31) :=
  ReadyHeader j.data.root ∧ Star.billEnd t j.size j.data (j.state t) = 0
def covers (t : Tables31) (Ω : Family) :=
  if j.n=0 then Models t Ω (rawRow j.data.root)
  else ∃ i, i<j.n ∧ Models t Ω (fanRow j.n j.data.root i)
end Job

variable {Y : Config} (A : Faceted Y)
def Here (s : Plan) := ∃ (code : ℕ) (σ : Labels.Numbering),
  code ∈ s.terminals ∧ Labels.Realizes A σ code
def Orient (M : Hull27.Atlas) := M=A.atlas ∨ M=Surface.flip A.atlas
def LocalPrice (j : Job) {M : Hull27.Atlas} (g : Ground M (classOf A.atlas)) :=
  ∀ σ : Chart, Priced A (Star.allows (classOf A.atlas) (g.target σ),Star.published j.size j.data)

theorem close {M : Hull27.Atlas} (g : Ground M (classOf A.atlas)) (a : Actual A)
    (j : Job) (seed : Label) (pass : j.pass (classOf A.atlas))
    (p : LocalPrice A j g)
    (fold : Star.Cleared (classOf A.atlas) (Realizes g seed) (j.state (classOf A.atlas))) :
    ¬ j.covers (classOf A.atlas) (Realizes g seed) := by
  let t := classOf A.atlas
  have prices : ∀ T v, Realizes g seed T v → Proper T t v →
      Star.Rotation T ∧ Star.PriceOK t T j.size j.data := by
    rintro T v ⟨σ,rfl,_⟩ _
    refine ⟨rotation g σ,?_⟩
    rcases p σ with h|h|h
    · exact h
    · exact Redis.Data.price_ok a.ready h
    · exact FP.Tags.price_ok a.ready a.bounds a.minimal h
  obtain ⟨head,ok⟩ := pass
  unfold Job.covers
  by_cases z : j.n=0
  · rw [if_pos z]
    rw [Job.state,if_pos z] at ok fold
    exact Star.searchExclusion (g.atlas seed) prices head ok fold
  rw [if_neg z]
  rw [Job.state,if_neg z] at ok fold
  rintro ⟨i,hi,h⟩
  exact Star.forestExclusion (g.atlas seed) prices head ok fold hi h

abbrev Registry := ℕ → Set Job
variable (s : Plan) (profile : ℕ → Plan) (jobs : Registry)
def Includes := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
  HasRoot A → ¬ Here A s →
    ∃ j ∈ jobs (Census.index A), ∃ M, Orient A M ∧
      ∃ (g : Ground M (classOf A.atlas)) (seed : Label), j.covers (classOf A.atlas) (Realizes g seed)
def Trace := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
  ∀ j ∈ jobs (Census.index A), j.pass (classOf A.atlas)
def Stars := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
  ∀ j ∈ jobs (Census.index A), ∀ M, Orient A M → ∀ g : Ground M (classOf A.atlas), LocalPrice A j g
def Folds := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
  Tables (profile (Census.index A)) → ¬ Here A s → ∀ j ∈ jobs (Census.index A), ∀ M, Orient A M →
  ∀ (g : Ground M (classOf A.atlas)) (seed : Label),
    Star.Cleared (classOf A.atlas) (Realizes g seed) (j.state (classOf A.atlas))

theorem branches (starts : Includes s jobs) (trace : Trace jobs) (stars : Stars jobs)
    (folds : Folds s profile jobs) : Branches s profile := by
  intro Y A a live _ tables root
  change Here A s
  by_contra no
  obtain ⟨j,hj,M,hM,g,seed,hit⟩ := starts A a live root no
  exact close A g a j seed (trace A a live j hj) (stars A a live j hj M hM g)
    (folds A a live tables no j hj M hM g seed) hit
end
end T31.Assembly.Run
