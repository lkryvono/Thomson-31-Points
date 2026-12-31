module
public import T31.Trade13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open CaseGeometry Face Finset Rims Search.P
noncomputable section

/-- An arithmetic job list. A check can be factored out once per distinct
geometry, projection, slab, trade and path. The semantics only require
membership of the needed jobs, allowing the use of sparse slope sets. -/
structure Job where
  trade : Trade
  U : ℕ
  z : ℕ
  b : ℕ
  i : ℕ

def Job.check (j : Job) := j.trade.check j.U j.z j.b j.i
structure Tables where
  jobs : List Job
  rings : List Ring
def Tables.check (d : Tables) := d.jobs.all Job.check && d.rings.all Ring.check

variable {Y : Config} (A : Faceted Y)
structure Reads (d : Tables) (P : Plan) (i : Label) (r : Ring) (v : ℕ → Label) (x : ℕ → ℕ) : Prop where
  listed : r ∈ d.rings
  wheel : Wheel A i v
  length : Assembly.deg A i = r.n+2
  bins : ∀ j<r.n+2, x j<48
  wrap : x (r.n+2) = x 0
  bare : (r.bare:ℝ) ≤ ∑ j ∈ A.neighbors i, P.base i j
  data : ∀ t ∈ r.opts (x 0), ∀ j<r.n+2, ∃ u : Trade,
    (⟨u,r.M t.1 j,r.Z t.1,x j,x (j+1)⟩ : Job) ∈ d.jobs ∧ u.Fits A P i (v (j+1)) (x j)

structure Inputs (d : Tables) (allows : PartialKey) (price : Entry) (lane : ℕ)
    extends LaneBudget allows price lane where
  data : Plan
  low : Label → ℝ
  valid : data.Valid A
  stars : ∀ i, ∃ r v x, Reads A d data i r v x ∧ p i ≤ r.v ∧ low i ≤ (r.low:ℝ)
  rounding : Plan.upper ≤ Fix.sc*data.p.base + (∑ i, low i) + 10*(B:ℝ)

variable {A} {d : Tables}
theorem Reads.pay {P : Plan} {i : Label} {r : Ring} {v : ℕ → Label} {x : ℕ → ℕ}
    (h : Reads A d P i r v x) (g : Ready31 A) (z : d.check = true) :
    10*(r.v:ℝ)+r.low ≤ P.bill A i := by
  simp only [Tables.check,Bool.and_eq_true,List.all_eq_true] at z
  apply r.word (z.2 r h.listed) g (v:=v) (x:=x)
  refine ⟨h.wheel,h.length,h.bins,h.wrap,h.bare,?_⟩
  intro t ht j hj
  obtain ⟨u,k,m⟩ := h.data t ht j hj
  have b : x (j+1)<48 := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with e|e
    · change j+1=r.n+2 at e;rw [e,h.wrap];exact h.bins 0 (by omega)
    · exact h.bins _ e
  exact u.sound g (h.bins _ hj) b (z.1 _ k) m.left m.right m.coeff m.spoke

theorem Tables.price_ok {allows : PartialKey} {price : Entry} (g : Ready31 A) (hy : minimizes Y)
    (inputs : ∀ lane, lane<4 → Nonempty (Inputs A d allows price lane))
    (h : d.check = true) : PriceOK allows price := by
  apply Plan.price_ok g hy
  intro lane hl
  obtain ⟨a⟩ := inputs lane hl
  refine ⟨⟨a.toLaneBudget,a.data,a.low,a.valid,?_,a.rounding⟩⟩
  intro i
  obtain ⟨r,v,x,u,m,l⟩ := a.stars i
  have e : (a.p i:ℝ) ≤ r.v := by exact_mod_cast m
  linarith only [u.pay g h,e,l]
end
end T31.Words
