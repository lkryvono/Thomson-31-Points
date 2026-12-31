module
public import T31.Keys13
public import T31.InitialPay

/-!
# The statements about the stars

A star is a vertex of the hull with its neighbours. This file states what the parts of the proof about the
stars have to show and how they fit together: `CountsGoal` derives from them which classes are possible,
and `SearchGoal` derives the prices that the search in a class uses.

In the note `AnalyticArguments/analytic_arguments.pdf` the fee of a star is called the price of a word
(Section 9), and a contract is called a certificate.
-/

@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 T31.Search.Surface.Invoice T31.Search.Packed.Star
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

/-- DP step h starts at spoke v h. In the reflected tour its physical
oriented face starts at v (h+1). The spoke bonus stays at v h. -/
def start (v : ℕ → T31.Label) (rev : Bool) (h : ℕ) :=
  bif rev then v (h+1) else v h
def finish (v : ℕ → T31.Label) (rev : Bool) (h : ℕ) :=
  bif rev then v h else v (h+1)
variable {Y : Config}
structure Tour (A : Faceted Y) (i : T31.Label) (v : ℕ → T31.Label) (rev : Bool) : Prop where
  edge : ∀ h, A.Edge i (v h)
  face : ∀ h, A.atlas.turn (start v rev h) i = finish v rev h
  wrap : v (deg A i) = v 0
  spokeSum : ∀ f : T31.Label → ℝ,
    ∑ y ∈ A.neighbors i, f y = ∑ h ∈ Finset.range (deg A i), f (v h)
  faceSum : ∀ f : T31.Label → ℝ,
    ∑ y ∈ A.neighbors i, f y = ∑ h ∈ Finset.range (deg A i), f (start v rev h)

def order (w : ℕ → T31.Label) (n k : ℕ) (rev : Bool) (h : ℕ) :=
  w ((k+(bif rev then n-h%n else h%n))%n)

/-- Any cyclic offset in either direction. -/
def Tours : Prop :=
  ∀ {Y : Config} (A : Faceted Y) (i : T31.Label) (w : ℕ → T31.Label),
    Ready31 A → Rims.Wheel A i w → ∀ k rev, Tour A i (order w (deg A i) k rev) rev

def turned (w k : Nat) (rev : Bool) :=
  let n := Slip.center w + 4
  numeral (fun h => Slip.letter w ((k+(bif rev then n-h else h))%n) + 1) n
def CoveredFees (A : Faceted Y) (a : Menu) (p : Charges) :=
  ∀ l, 0<l → l<4 → ∀ i, ∃ w v, Slip.Seen A i w v ∧
     ∀ k < Slip.center w + 4, ∀ rev, a.fee l (Slip.center w + 4) (turned w k rev) ≤ p l i

/-- The search covers the physical hull. -/
def Covers : Prop :=
  ∀ {Y : Config} (A : Faceted Y) (a : Menu) (p : Charges), Ready31 A → CoveredFees A a p →
    ∀ M, Run.Orient A M → ∀ t, ∀ g : T31.Search.Surface.Ground M t, ∀ σ, a.Covers (g.target σ) σ p

/-- All indices below are degree minus four. The label l also records
the angular class of the word. The transfer polynomial switches just
above .852. A matrix name is its complete packed integer. -/
structure Palette where
  bin : ℝ → ℕ
  weight : ℕ → ℕ
  cost : ℕ → ℕ → ℕ → ℤ
  tax : ℕ → ℕ → ℕ → ℕ → ℤ
  transfer : ℕ → ℕ → ℝ → ℝ
  line : ℕ → ℕ → ℕ → ℕ → Prop
  axis : ℕ → ℕ → ℕ → ℕ → Prop
  target : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop

def ChargeAt (d : Palette) (a : Charge) (r : ℝ) (i j k o l : ℕ) :=
  d.line i j k l ∧ d.axis i j k o ∧
  a.w = (d.weight l:ℝ)/10000000 ∧ a.mean = 2*Real.pi/((i+4:ℕ):ℝ) ∧
  a.c = (d.cost l j k:ℝ) ∧ 2*a.debit = (d.tax i j k o:ℝ) ∧ a.t = d.transfer i o r

def swap (s : Sector) : Sector := ⟨s.p,s.r,s.v,s.u,s.A,s.C,s.B⟩
def orient (s : Sector) (rev : Bool) := bif rev then swap s else s
/-- Matrix row = s.v (first spoke), column = s.u (second spoke).
o is the opposite vertex on the far side of the rim edge, p precedes
the first spoke and q follows the second in the DP direction. -/
def Call (d : Palette) (s : Sector) (z J : ℕ) :=
  ∃ i j k p q o l m n,
    d.target l p j k q z J ∧ ChargeAt d s.A s.r i j k o l ∧
    ChargeAt d s.B s.u j i k q m ∧ ChargeAt d s.C s.v k i j p n

/-- Produce the physical keys, including both endpoints of all
three axes. The second alternative sorts the two flank labels. -/
structure Sectors (d : Palette) (m : Shelf) (b : Radials) (w : Stock) : Prop where
  valid : m.Valid w
  small : ∀ r, d.bin r < 48
  locate : ∀ {Y : Config} (A : Faceted Y), Actual A → ∀ P : Words.Plan, P.p = (b.T.c b.L).price →
    ∀ i y, A.Edge i y → ∀ rev z J,
    let s := orient (P.face A i y) rev
    Call d s z J → ReadsAt m b w s z J (d.bin s.v) (d.bin s.u) ∨
      ReadsAt m b w (swap s) z J (d.bin s.v) (d.bin s.u)

structure Schedule (d : Palette) (A : Faceted Y) (P : Words.Plan)
    (i : T31.Label) (q : Orbit.Wheel) (v : ℕ → T31.Label) (rev : Bool) : Prop where
  length : deg A i = q.n+2
  bare : (q.bare:ℝ) ≤ ∑ j ∈ A.neighbors i, P.base i j
  data : ∀ a, ∀ h<q.n+2,
    let y := start v rev h
    let s := orient (P.face A i y) rev
    let o := (q.offer a h).val
    Call d s o.u o.J ∧
    (Call d s o.v o.K ∨ (o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)) ∧
    (o.a:ℝ) = P.a i y ∧
    money (_root_.Speed.G.get o.P (d.bin (chord Y i (v h)))) ≤ P.sp i (v h)

/-- The matching proof in Certified selects a path of the
contract. All matrix identifiers and all charges must match the palette.
`Tour` is supplied for the chosen offset and handedness. -/
structure Listing (d : Palette) (A : Faceted Y) (c : Contract) (p : T31.Label → ℕ) where
  args : Proposal
  price : (table c.s.val.key).p = (c.b.T.c c.b.L).price
  stars : ∀ i, ∃ w, posted c.s.val.words w ∧ c.s.val.Match A i w ∧ p i = c.s.val.fee w ∧
    ∀ j, j<c.pool.size → c.pool.matching j w = true →
      ∃ v k rev, Rims.Wheel A i v ∧ Schedule d A (args.plan A (table c.s.val.key)) i
        (c.paths j) (order v (deg A i) k rev) rev

def Catalog := Contract → Palette
def Geometry (D : Catalog) (xs : Registry) :=
  ∀ c ∈ xs, ∃ m, Sectors (D c) m c.b c.d.stock
def Negative (D : Catalog) (xs : Registry) :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → ∀ c ∈ xs, c.s.val.key=index A →
    c.s.val.net<0 → ∃ p, Nonempty (Listing (D c) A c p)
def Offered (D : Catalog) (A : Faceted Y) (xs : Registry) (p : T31.Label → ℕ) (B : ℕ) :=
  (∃ c ∈ xs, c.s.val.key=index A ∧ c.s.val.net=(B:ℤ) ∧ Nonempty (Listing (D c) A c p)) ∨
  (∃ s ∈ fp, s.1.key=index A ∧ s.1.net=(B:ℤ) ∧ s.1.Reads A p)
def Positive (D : Catalog) (xs : Registry) (key : ℕ) (a : Menu) :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → index A=key → ∃ p : Charges,
    (∀ l, 0<l → l<4 → 0<a.B l ∧ Offered D A xs (p l) (a.B l)) ∧ CoveredFees A a p

/-- Counts after the geometry and the negative contracts. -/
def CountsGoal : Prop :=
  ∀ D xs, Tours → Geometry D xs → Negative D xs → Backed xs →
    LineUp (xs.map Contract.s) → T31.Assembly.Counts

/-- The exact two hypotheses replacing Reads in funded. -/
def Loaded (A : Faceted Y) (a : Menu) (t : Tables31) :=
  ∃ p : Charges, a.Funded p ∧ ∀ M, Run.Orient A M →
    ∀ g : T31.Search.Surface.Ground M t, ∀ σ, a.Covers (g.target σ) σ p
def SearchGoal : Prop :=
  ∀ D xs key a, Tours → Covers → Geometry D xs → Positive D xs key a → Backed xs →
    (∃ r u, (Fold31.scheme r u).Valid) → ∀ {Y : Config} (A : Faceted Y), Actual A →
    index A=key → ∀ t, Loaded A a t
end G16.Bridge
end
