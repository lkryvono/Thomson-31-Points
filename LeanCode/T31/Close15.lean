module
public import T31.Contract13
public import T31.Exclusions15

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Census
open Rims Outer Face Words Speed CaseGeometry Search.P Axes Finset Assembly
noncomputable section

/-- Raw integer units are 10^-9. A budget can be strictly negative.
The rounding test is exactly the upper endpoint used for the prices. -/
structure Source {Y : Config} (A : Faceted Y) where
  plan : Words.Plan
  L : Library
  d : Tables
  raw : Label → ℕ
  low : Label → ℤ
  B : ℤ
  good : (L.check && d.check) = true
  valid : plan.Valid A
  stars : ∀ i, ∃ r v x, L.Reads A d plan i r v x ∧ raw i ≤ r.v ∧ low i ≤ r.low
  rounding : Plan.upper ≤ Fix.sc*plan.p.base + (∑ i, (low i:ℝ)) + 10*(B:ℝ)

variable {Y : Config} {A : Faceted Y}
theorem Source.bound (s : Source A) (g : Ready31 A) (hy : minimizes Y) :
    (∑ i, (s.raw i:ℤ)) ≤ s.B := by
  obtain ⟨hl,hd⟩ := Bool.and_eq_true _ _ |>.mp s.good
  have full : ∀ i, 10*(s.raw i:ℝ)+(s.low i:ℝ) ≤ s.plan.bill A i := by
    intro i
    obtain ⟨r,v,x,u,m,n⟩ := s.stars i
    have read : Words.Reads A s.d s.plan i r v x := by
      refine ⟨u.listed,u.wheel,u.length,u.bins,u.wrap,u.bare,?_⟩
      intro t ht j hj
      obtain ⟨z,k,l,q,a,b⟩ := u.data t ht j hj
      exact ⟨z,k,s.L.covered hl l,s.L.covered hl q,a,b⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr m) (by norm_num))
      (Int.cast_le.mpr n)).trans (read.pay g hd)
  have f := sum_le_sum (s:=univ) (fun i _ => full i)
  rw [sum_add_distrib,← mul_sum] at f
  have z : ∑ i, (s.raw i:ℝ) ≤ (s.B:ℝ) := by
    linarith only [f,(Plan.hull g s.valid).trans (Plan.ceiling hy),s.rounding]
  exact_mod_cast z

structure Shift (s : Source A) where
  d : Redis.Data
  col : Label → ℕ
  cap : ℕ
  palette : d.Palette A col cap
  check : d.check = true
  floor : ∀ i, d.low (col i) ≤ d.moved A col s.raw i

def Shift.adjusted {s : Source A} (d : Shift s) (i : Label) :=
  (d.d.moved A d.col s.raw i - d.d.low (d.col i)).toNat

theorem Shift.bound {s : Source A} (d : Shift s) (g : Ready31 A) (hy : minimizes Y) :
    (∑ i, (d.adjusted i:ℤ)) ≤ d.d.limit d.col s.B := by
  have a : ∀ i, (d.adjusted i:ℤ) = d.d.moved A d.col s.raw i - d.d.low (d.col i) :=
    fun i => Int.toNat_of_nonneg (sub_nonneg.mpr (d.floor i))
  simp_rw [a]
  exact Redis.Data.at_most g d.palette d.check (s.bound g hy)

/-- Direct or redistributed class estimate, with the conversion back to
units of 10^-10. Both branches use the same raw theorem. -/
def Cut (A : Faceted Y) (r : Row) : Prop :=
  ∃ s : Source A, (r.source < 2 ∧ 10*s.B + r.margin ≤ 0) ∨
    (r.source = 2 ∧ ∃ d : Shift s, 10*d.d.limit d.col s.B + r.margin ≤ 0)

def Sources (A : Faceted Y) :=
  ∀ r ∈ rows, 0 < r.margin → r.id=index A → Cut A r

theorem receipts (g : Ready31 A) (hy : minimizes Y) (h : Sources A) : Receipts A := by
  intro r m k e
  have close : ∀ (u : Label → ℕ) (b : ℤ), (∑ i, (u i:ℤ)) ≤ b → 10*b+r.margin ≤ 0 →
      ∃ costs : Label → ℕ, (∑ i, (costs i:ℤ)) + r.margin ≤ 0 := by
    intro u b x y
    refine ⟨fun i => 10*u i,?_⟩
    simp only [Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
    omega
  obtain ⟨s,⟨_,p⟩|⟨_,d,p⟩⟩ := h r m k e
  · exact close _ _ (s.bound g hy) p
  · exact close _ _ (d.bound g hy) p

theorem remaining (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (h : Sources A) : index A ∈ live :=
  classify g hi lo (receipts g hy h)
end
end T31.Census
