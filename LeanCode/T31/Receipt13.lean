module
public import T31.Certificates.Stock.Stock13
public import T31.UseOrbit

@[expose] public section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open T31 T31.Words T31.Sorted T31.Axes T31.Rims T31.Face
namespace G16.Production
noncomputable section
namespace TraceUse
structure Corner (b : Radials) (a c d : Tag) (i j k : Bool) (x : Sample) : Prop where
  wage : x.d.geom.W = b.W
  centre : Hit b a i true (Speed.G.node x.d.geom.N x.p) x.d.U x.k (Speed.G.get x.d.O (x.q%162))
  next : Hit b c j false (Speed.G.node x.d.geom.N x.u) x.d.B x.m (Speed.G.get x.d.S (x.q/162))
  last : Hit b d k false (Speed.G.node x.d.geom.N x.v) x.d.C x.n (Speed.G.get x.d.T (x.q/162))

variable {b : Radials} {d : Stock} {w : ℕ → Pane.Inputs} {tr : Axes.Trace}
def Aligned (b : Radials) (tr : Axes.Trace) :=
  ∀ i j k, Corner b tr.a tr.b tr.c i j k (tr.data i j k)
theorem checks (p : Paid b) (h : Aligned b tr) : tr.checks b.T b.L = true := by
  have a (i j k : Bool) : tr.one b.T b.L i j k = true := by
    have e := h i j k
    have l := legal (p.slopes _ _ e.centre.line) (p.slopes _ _ e.next.line) (p.slopes _ _ e.last.line)
    rw [← e.wage] at l
    simp only [Axes.Trace.one,Bool.and_eq_true]
    exact ⟨⟨⟨l,(e.centre.paid p).2⟩,(e.next.paid p).2⟩,(e.last.paid p).2⟩
  have e := h false false false
  simp only [Axes.Trace.checks,Axes.Trace.both,a,Bool.and_true,Bool.and_eq_true]
  exact ⟨⟨(e.centre.paid p).1,(e.next.paid p).1⟩,(e.last.paid p).1⟩

/-- All eight selected addresses refer to the paid ledger. -/
def Selected (b : Radials) (d : Stock) (w : ℕ → Pane.Inputs) (s : Sector) (z y : ℕ) :=
  ∃ tr : Axes.Trace, tr.Selection b.T b.L s z ∧ Aligned b tr ∧
    ∀ i j k, ∃ r : Place, r.At d y ∧ tr.data i j k = r.read d w
def samples (tr : Axes.Trace) := [false,true].flatMap fun i =>
  [false,true].flatMap fun j => [false,true].map fun k => tr.data i j k
theorem lower (p : Paid b) (h : Accepted d w) {s : Sector} {z y : ℕ}
    (m : Selected b d w s z y) : money y ≤ s.R + Words.slope z * s.Δ := by
  obtain ⟨tr,v,f,keys⟩ := m
  have a : ∀ t ∈ samples tr, Ready t y = true ∧ Linked t := by
    intro t ht
    obtain ⟨i,_,u⟩ := List.mem_flatMap.mp ht
    obtain ⟨j,_,u⟩ := List.mem_flatMap.mp u
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp u
    obtain ⟨r,q,e⟩ := keys i j k
    rw [e]
    exact h r y q
  have x : Complete (samples tr) y :=
    ⟨List.all_eq_true.mpr (fun _ q => (a _ q).1),fun _ q => (a _ q).2⟩
  apply Sorted.lower x
  apply Axes.Trace.covered _ b.T b.L p.cert (checks p f) v
  intro i j k
  apply List.mem_flatMap.mpr
  refine ⟨i,?_,List.mem_flatMap.mpr ⟨j,?_,List.mem_map.mpr ⟨k,?_,rfl⟩⟩⟩
  all_goals simp
end TraceUse
end
end G16.Production

-- The local theorem audit includes private lemmas.
