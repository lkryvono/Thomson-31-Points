module
public import T31.R6.Reduce
public import T31.Exclusions15
public import T31.FP17
public import T31.GeoRoot

@[expose] public section

/-! Composition using local price evidence. The class number is determined by the
actual hull, so the four lane bounds need only hold for its own class. -/
namespace T31.Assembly
open CaseGeometry Search.Surface
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Actual {Y : Config} (A : Faceted Y) : Prop where
  minimal : minimizes Y
  bounds : Bounds31 Y
  ready : Ready31 A
  max : ∀ i, deg A i ≤ 8
  eight : (Assembly.eight A).card ≤ 1

variable {Y : Config} (A : Faceted Y) (s : Plan)
def Priced (x : Search.P.PartialKey × Search.P.Entry) :=
  Search.P.PriceOK x.1 x.2 ∨
  (∀ lane, lane < 4 → Nonempty (Redis.Data.Lane A x.1 x.2 lane)) ∨
  (∀ lane, lane < 4 → Nonempty (FP.Tags.Lane A x.1 x.2 lane))

theorem Actual.prices {A : Faceted Y} (a : Actual A)
    (pr : ∀ x ∈ s.prices, Priced A x) : Prices s := by
  intro x hx
  rcases pr x hx with t|t|t
  · exact t
  · exact Redis.Data.price_ok a.ready t
  · exact FP.Tags.price_ok a.ready a.bounds a.minimal t

def HasRoot :=
  let t := classOf A.atlas
  let n := center t
  ∃ seed w, deg A seed=n ∧ w∈rootList t n ∧ Present A.atlas seed t (fanHeader n w)

def Counts := ∀ {Y : Config} (A : Faceted Y), Actual A → Census.Receipts A
variable (profile : ℕ → Plan)
def ClassPrices :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
    ∀ x ∈ (profile (Census.index A)).prices, Priced A x
def ClassTables :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
    Tables (profile (Census.index A))
def Branches :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A ∈ Census.live →
    Prices (profile (Census.index A)) → Tables (profile (Census.index A)) → HasRoot A →
    ∃ (code : ℕ) (σ : Labels.Numbering), code ∈ s.terminals ∧ Labels.Realizes A σ code

def lastPlan := {s with prices := ∅, tables := ∅}
theorem withClasses (degrees : P11) (count : P12)
    (counts : Counts) (prices : ClassPrices profile) (tables : ClassTables profile)
    (search : Branches s profile) (route : Route s) (labels : LabelsOK s) (cover : Cover s) :
    Classification := by
  apply classify (lastPlan s) T31.p3 degrees count T31.common_for_classify
    (by intro x hx;cases hx) (by intro x hx;cases hx) _ route labels cover
  intro _ _ Y A hy b g hi lo
  have a : Actual A := ⟨hy,b,g,hi,lo⟩
  have live := Census.classify g hi lo (counts A a)
  exact search A a live (a.prices _ (prices A a live)) (tables A a live) (rootCoverage g hi lo)
end
end T31.Assembly
