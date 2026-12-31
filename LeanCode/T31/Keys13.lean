module
public import T31.ReadPrice
public import T31.Cashed13
@[expose] public section
noncomputable section
namespace G16.Production
open T31 T31.Words T31.Slip TraceUse T31.CaseGeometry T31.Face T31.Assembly T31.Rims T31.Census T31.Redis Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

structure Shelf where
  K : ℕ
  targets : List Toll.Target
def Shelf.Valid (m : Shelf) (d : Stock) := Toll.Target.Pass d.a m.K m.targets

/-- Fixed indices for a radial box. None of the eight indices depend on
the unpublished packed intermediates used to certify a page. -/
structure Keys where
  first : Axes.Tag
  next : Axes.Tag
  last : Axes.Tag
  slots : Bool → Bool → Bool → Place
def Keys.trace (x : Keys) (d : Stock) (w : ℕ → Pane.Inputs) : Axes.Trace :=
  ⟨x.first,x.next,x.last,fun a f g => (x.slots a f g).read d w⟩
def blank : ℕ → Pane.Inputs := fun _ _ => 0
def ReadsAt (m : Shelf) (b : Radials) (d : Stock) (s : Sector) (z J i j : ℕ) :=
  ∃ x : Keys, ∃ t ∈ m.targets, t.J = J ∧ i<m.K ∧ j<m.K ∧
     (x.trace d blank).Selection b.T b.L s z ∧ Aligned b (x.trace d blank) ∧
     ∀ a f g, Address (x.slots a f g) d m.K i j t

variable {b : Radials} {d : Stock} {m : Shelf} {s : Sector} {z J i j : ℕ}
theorem fixed (p : m.Valid d) (r : ReadsAt m b d s z J i j) (w : ℕ → Pane.Inputs) :
    Selected b d w s z (mat J i j) := by
  obtain ⟨x,t,h,rfl,u,v,a,k,loc⟩ := r
  apply read_matrix (tr:=x.trace d w) p h u v
  · exact ⟨a.price,a.first,a.next,a.last,a.x,a.y,a.w⟩
  · intro l n g
    have h := k l n g
    exact ⟨h.wage,h.centre,h.next,h.last⟩
  · exact fun l n g => ⟨_,loc l n g,rfl⟩

variable {Y : Config} {A : Faceted Y} {P : Words.Plan} {u : T31.Label}
structure Orders (m : Shelf) (b : Radials) (d : Stock) (A : Faceted Y)
    (P : Words.Plan) (i : T31.Label) (q : Orbit.Wheel) (v : ℕ → T31.Label) (x : ℕ → ℕ) : Prop where
  wheel : Rims.Wheel A i v
  length : Assembly.deg A i = q.n+2
  bins : ∀ j<q.n+2, x j<48
  wrap : x (q.n+2) = x 0
  bare : (q.bare:ℝ) ≤ ∑ j ∈ A.neighbors i, P.base i j
  data : ∀ a, ∀ j<q.n+2,
    let y := v (j+1)
    let o := (q.offer a j).val
    ReadsAt m b d (P.face A i y) o.u o.J (x j) (x (j+1)) ∧
    (ReadsAt m b d (P.face A i y) o.v o.K (x j) (x (j+1)) ∨
      (o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)) ∧
    (o.a:ℝ) = P.a i y ∧ money (_root_.Speed.G.get o.P (x j)) ≤ P.sp i y

theorem Orders.use {q : Orbit.Wheel} {v : ℕ → T31.Label} {x : ℕ → ℕ}
    (h : Orders m b d A P u q v x) (ok : m.Valid d)
    (w : ℕ → Pane.Inputs) (opts : ℕ → Words.Path.Choices) :
    Guide b d w A P u q v x opts := by
  refine ⟨h.wheel,h.length,h.bins,h.wrap,h.bare,?_⟩
  intro t _ j hj
  obtain ⟨l,r,a,c⟩ := h.data t.1 j hj
  exact ⟨⟨fixed ok l w,r.imp_left (fun z => fixed ok z w)⟩,a,c⟩

structure Listings (m : Shelf) (A : Faceted Y) (c : Contract) (p : T31.Label → ℕ) where
  args : Proposal
  stars : ∀ i, ∃ w, posted c.s.val.words w ∧ c.s.val.Match A i w ∧ p i = c.s.val.fee w ∧
    ∀ j, j<c.pool.size → c.pool.matching j w = true → ∃ v y,
      Orders m c.b c.d.stock A (args.plan A (table c.s.val.key)) i (c.paths j) v y

def Listings.access {c : Contract} {p : T31.Label → ℕ} (h : Listings m A c p)
    (ok : m.Valid c.d.stock) : Access A c p where
  args := h.args
  stars := by
    intro i
    obtain ⟨w,u,r,s,t⟩ := h.stars i
    refine ⟨w,u,r,s,?_⟩
    intro j b e x _ opts _
    obtain ⟨v,y,order⟩ := t j b e
    exact ⟨v,y,order.use ok x opts⟩
end G16.Production
end
