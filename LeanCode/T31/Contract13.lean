module
public import T31.Trace13
public import T31.Proof13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Words Speed CaseGeometry Search.P
noncomputable section

/-- A trace binds the eight geometric probes to a layer. Distinct traces
may share the same arithmetic jobs. Each needed sector must have a trace
in the checked set on each side of its interpolation knot. -/
structure Library where
  T : Outer.Table
  L : Radius
  probes : List Trace

namespace Library
variable (c : Library)
def check := Outer.verify c.T.h c.T.raw && c.probes.all (fun d => d.checks c.T c.L)
def uses (xs : List Sample) (s : Sector) (z : ℕ) :=
  ∃ d ∈ c.probes, d.Selection c.T c.L s z ∧ ∀ i j k, d.data i j k ∈ xs

theorem covered (ok : c.check = true) {xs : List Sample} {s : Sector} {z : ℕ}
    (h : c.uses xs s z) : Covered xs s z := by
  obtain ⟨d,m,t,l⟩ := h
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  exact d.covered c.T c.L ok.1 (ok.2 d m) t l

variable {Y : Config} (A : Faceted Y)
structure Reads (d : Tables) (P : Plan) (i : Label) (r : Ring) (v : ℕ → Label) (x : ℕ → ℕ) : Prop where
  listed : r ∈ d.rings
  wheel : Wheel A i v
  length : Assembly.deg A i = r.n+2
  bins : ∀ j<r.n+2, x j<48
  wrap : x (r.n+2) = x 0
  bare : (r.bare:ℝ) ≤ ∑ j ∈ A.neighbors i, P.base i j
  data : ∀ t ∈ r.opts (x 0), ∀ j<r.n+2, ∃ u : Trade,
    (⟨u,r.M t.1 j,r.Z t.1,x j,x (j+1)⟩ : Words.Job) ∈ d.jobs ∧
    c.uses u.xs (P.face A i (v (j+1))) u.u ∧ c.uses u.ys (P.face A i (v (j+1))) u.v ∧
    (u.a:ℝ) = P.a i (v (j+1)) ∧ Words.money (G.get u.P (x j)) ≤ P.sp i (v (j+1))

structure Input (d : Tables) (allows : PartialKey) (price : Entry) (lane : ℕ)
    extends LaneBudget allows price lane where
  data : Plan
  low : Label → ℝ
  valid : data.Valid A
  stars : ∀ i, ∃ r v x, c.Reads A d data i r v x ∧ p i ≤ r.v ∧ low i ≤ (r.low:ℝ)
  rounding : Plan.upper ≤ Fix.sc*data.p.base + (∑ i, low i) + 10*(B:ℝ)

variable {A} {c : Library} {d : Tables} {allows : PartialKey} {price : Entry} {lane : ℕ}
theorem evidence (ok : c.check = true) (h : c.Input A d allows price lane) :
    Nonempty (Inputs A d allows price lane) := by
  refine ⟨⟨h.toLaneBudget,h.data,h.low,h.valid,?_,h.rounding⟩⟩
  intro i
  obtain ⟨r,v,x,u,m,n⟩ := h.stars i
  refine ⟨r,v,x,⟨u.listed,u.wheel,u.length,u.bins,u.wrap,u.bare,?_⟩,m,n⟩
  intro t ht j hj
  obtain ⟨z,k,l,q,a,b⟩ := u.data t ht j hj
  exact ⟨z,k,c.covered ok l,c.covered ok q,a,b⟩

theorem price_ok (g : Ready31 A) (hy : minimizes Y)
    (inputs : ∀ k, k<4 → Nonempty (c.Input A d allows price k))
    (h : (c.check && d.check) = true) : PriceOK allows price := by
  rw [Bool.and_eq_true] at h
  apply Tables.price_ok g hy _ h.2
  intro k hk
  obtain ⟨x⟩ := inputs k hk
  exact evidence h.1 x
end Library
end
end T31.Axes
