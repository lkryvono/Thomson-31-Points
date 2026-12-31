module
public import T31.Settlement

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace T31.Slip
open CaseGeometry Face Rims Finset Assembly Census Redis Words Ledger15 Search
noncomputable section

/-- A fold receipt uses the W and T of Fold31 both in the tag check and
when invoking validity. The latter is the external P16 certificate. -/
structure Folded where
  key : ℕ
  low : ℕ → ℤ
  net : ℤ
  words : Blocks
namespace Folded
variable (s : Folded)
structure Verified : Prop where
  funds : 0 ≤ bill s.key s.low + 10*s.net
  slips : s.words.all (holds (folded Fold31.tags Fold31.q s.low)) = true
def Reads {Y : Config} (A : Faceted Y) (p : T31.Label → ℕ) :=
  ∀ i, ∃ w v, posted s.words w ∧ Seen A i w v ∧ p i = charge w
variable {Y : Config} {A : Faceted Y} {p : T31.Label → ℕ} {s : Folded}

theorem limit (g : Ready31 A) (hy : minimizes Y) (b : Bounds31 Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (k : s.key=index A) (ok : s.Verified)
    (f : ∃ r t, (Fold31.scheme r t).Valid) (h : s.Reads A p) :
    (∑ i, (p i:ℤ)) ≤ s.net := by
  obtain ⟨r,t,hf⟩ := f
  choose w v a u z using h
  let L := fun i => tag (w i)
  have st (i) := fp_at (f:=Fold31.scheme r t) (any_word ok.slips (a i)) (u i)
  have e : Fold31.tags.color L = color A := funext (fun i => (st i).2.1)
  have co : Coloring A (Fold31.tags.color L) 1 := e.symm ▸ palette_color g hi lo
  have top := FP.Tags.upper (u:=L) g b co hf (Fold31.checked r t) (fun i => (st i).1)
  have y : energy Y ≤ FP.V := (Orbit.minimum_ceiling hy).le
  have rhs := top.trans (mul_nonpos_of_nonneg_of_nonpos P16.pos.le (sub_nonpos.mpr y))
  simp_rw [← FP.Tags.score,e] at rhs
  have z1 := sum_le_sum (s:=univ) (fun i _ => (st i).2.2)
  rw [sum_add_distrib,← mul_sum] at z1
  rw [← Int.cast_sum, Int.cast_nonpos] at rhs
  have h0 := ok.funds
  rw [k,billed g hi lo] at h0
  simp only [z]
  unfold L at rhs
  linarith only [rhs,z1,h0]
end Folded

abbrev Approved := {s : Sheet // s.Verified}
abbrev Confirmed := {s : Folded // s.Verified}
def aligned (s : Approved) := (s.1.key,-10*s.1.net)
def lineKey (r : Census.Row) := (r.id,r.margin)
def LineUp (book : List Approved) := book.map aligned = rows.map lineKey
variable {Y : Config} {A : Faceted Y} {book : List Approved} {fps : List Confirmed}

/-- This input asks for an actual word and a P13 trace for each vertex
in the excluded class. The signs and the list of exclusions are checked. -/
def Exclusions (A : Faceted Y) (book : List Approved) :=
  ∀ s ∈ book, s.1.key=index A → s.1.net<0 → ∃ p, Nonempty (s.1.Reads A p)

theorem receipts (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (al : LineUp book) (h : Exclusions A book) :
    Receipts A := by
  intro r m pos same
  have a : lineKey r ∈ book.map aligned := by
    rw [show book.map aligned = _ from al]
    exact List.mem_map_of_mem m
  obtain ⟨s,u,eq⟩ := List.mem_map.mp a
  obtain ⟨key,cost⟩ := Prod.mk.inj eq
  have k := key.trans same
  obtain ⟨p,⟨t⟩⟩ := h _ u k (by omega)
  have step := Sheet.limit g hy hi lo k s.2 t
  refine ⟨fun i => 10*p i,?_⟩
  simp only [Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
  omega

theorem reduce (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (al : LineUp book) (h : Exclusions A book) :
    index A ∈ live := Census.classify g hi lo (Slip.receipts g hy hi lo al h)

def Account (A : Faceted Y) (book : List Approved) (fps : List Confirmed)
    (p : T31.Label → ℕ) (B : ℕ) :=
  (∃ s ∈ book, s.1.key=index A ∧ s.1.net=(B:ℤ) ∧ Nonempty (s.1.Reads A p)) ∨
  (∃ s ∈ fps, s.1.key=index A ∧ s.1.net=(B:ℤ) ∧ s.1.Reads A p)

theorem Account.limit {p : T31.Label → ℕ} {B : ℕ}
    (h : Account A book fps p B) (g : Ready31 A) (hy : minimizes Y) (bo : Bounds31 Y)
    (hi : ∀ i, deg A i ≤ 8) (lo : (eight A).card ≤ 1)
    (f : ∃ r u, (Fold31.scheme r u).Valid) : ∑ i, p i ≤ B := by
  rcases h with ⟨s,_,e,v,⟨r⟩⟩|⟨s,_,e,v,r⟩
  · exact_mod_cast (Sheet.limit g hy hi lo e s.2 r).trans_eq v
  · exact_mod_cast (Folded.limit g hy bo hi lo e s.2 f r).trans_eq v

theorem price_ok {a : Tariff.Book} {t : Tables31} {T : Target}
    {b : Size31} {d : Data31}
    (g : Ready31 A) (hy : minimizes Y) (bo : Bounds31 Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (f : ∃ r u, (Fold31.scheme r u).Valid)
    (ok : a.check b d = true)
    (links : ∀ l, l<4 → 0<a.B l ∧
      ∃ order p, a.full t T order p l ∧ Account A book fps p (a.B l)) :
    Packed.Star.PriceOK t T b d := by
  apply Tariff.Book.settle ok
  intro l hl
  obtain ⟨k,o,u,h,q⟩ := links l hl
  refine ⟨k,o,u,h,?_⟩
  exact q.limit g hy bo hi lo f
end
end T31.Slip

-- The local theorem audit includes private lemmas.
