module
public import T31.Redeem13
public import T31.Accounts13

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
open T31 T31.Words T31.CaseGeometry T31.Face T31.Slip T31.Assembly T31.Rims T31.Census T31.Redis T31.Search
namespace G16.Production
noncomputable section
open Orbit Receipt31

structure Contract where
  s : Approved
  b : Radials
  d : Issue
  pool : Pool
  paths : Group
structure Funded (c : Contract) : Prop where
  cert : Certified c.s.val c.b c.d c.pool c.paths
  base : standard c.s = true

variable {Y : Config} {A : Faceted Y} {p : T31.Label → ℕ} {c : Contract}
structure Access (A : Faceted Y) (c : Contract) (p : T31.Label → ℕ) where
  args : Proposal
  stars : ∀ i, ∃ w, posted c.s.val.words w ∧ c.s.val.Match A i w ∧ p i = c.s.val.fee w ∧
    ∀ j, j<c.pool.size → c.pool.matching j w = true → ∀ u, Accepted c.d.stock u →
      ∀ opts, (c.paths j).check opts = true → ∃ v y,
      Guide c.b c.d.stock u A (args.plan A (table c.s.val.key)) i (c.paths j) v y opts

def readOf (h : Funded c) (a : Access A c p) : Reads c.b c.d.stock c.pool c.paths c.s.val A p where
  plan := a.args.plan A (table c.s.val.key)
  valid := a.args.sound A _ (correct _)
  base := by
    have e : c.s.val.base = baseOf c.s.val.key := of_decide_eq_true h.base
    rw [e]
    exact (baseline _).le
  atStar := a.stars

theorem Funded.limit (h : Funded c) (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (k : c.s.val.key=index A) (t : Access A c p) :
    (∑ i, (p i:ℤ)) ≤ c.s.val.net :=
  h.cert.limit g hy hi lo k (readOf h t)

abbrev Registry := List Contract
def Backed (x : Registry) := ∀ c ∈ x, Funded c
theorem checked {c : Contract} (h : Funded c) : Backed [c] := by
  intro u e
  rw [List.mem_singleton] at e
  exact e.symm ▸ h
theorem both {x y : Registry} (p : Backed x) (q : Backed y) : Backed (x++y) := by
  intro u h
  rcases List.mem_append.mp h with e|e
  · exact p _ e
  · exact q _ e

def Exits (A : Faceted Y) (b : Registry) :=
  ∀ c ∈ b, c.s.val.key=index A → c.s.val.net<0 → ∃ p, Nonempty (Access A c p)
def Available (A : Faceted Y) (b : Registry) (p : T31.Label → ℕ) (B : ℕ) :=
  (∃ c ∈ b, c.s.val.key=index A ∧ c.s.val.net=(B:ℤ) ∧ Nonempty (Access A c p)) ∨
  (∃ s ∈ fp, s.1.key=index A ∧ s.1.net=(B:ℤ) ∧ s.1.Reads A p)

variable {book : Registry}
theorem receipts (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (al : LineUp (book.map Contract.s)) (paid : Backed book)
    (h : Exits A book) : Receipts A := by
  intro r m pos same
  have a : lineKey r ∈ (book.map Contract.s).map aligned := by
    rw [show (book.map Contract.s).map aligned = _ from al]
    exact List.mem_map_of_mem m
  obtain ⟨s,u,eq⟩ := List.mem_map.mp a
  obtain ⟨c,ok,rfl⟩ := List.mem_map.mp u
  obtain ⟨key,cost⟩ := Prod.mk.inj eq
  have k := key.trans same
  obtain ⟨p,⟨t⟩⟩ := h _ ok k (by omega)
  have step := (paid c ok).limit g hy hi lo k t
  refine ⟨fun i => 10*p i,?_⟩
  simp only [Nat.cast_mul,Nat.cast_ofNat,← Finset.mul_sum]
  omega

theorem price_ok {a : Tariff.Book} {t : Tables31} {T : Target}
    {b : Size31} {d : Data31}
    (g : Ready31 A) (hy : minimizes Y) (bo : Bounds31 Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (f : ∃ r u, (Fold31.scheme r u).Valid)
    (ok : a.check b d = true) (paid : Backed book)
    (links : ∀ l, l<4 → 0<a.B l ∧
      ∃ order p, a.full t T order p l ∧ Available A book p (a.B l)) :
    Packed.Star.PriceOK t T b d := by
  apply Tariff.Book.settle ok
  intro l hl
  obtain ⟨k,o,u,h,q⟩ := links l hl
  refine ⟨k,o,u,h,?_⟩
  rcases q with ⟨c,hc,e,v,⟨r⟩⟩|⟨s,_,e,v,r⟩
  · exact_mod_cast ((paid c hc).limit g hy hi lo e r).trans_eq v
  · exact_mod_cast (Folded.limit g hy bo hi lo e s.2 f r).trans_eq v
end
end G16.Production

-- The local theorem audit includes private lemmas.
