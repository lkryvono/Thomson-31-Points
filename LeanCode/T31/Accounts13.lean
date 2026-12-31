module
public import T31.R6.ActualRun
public import T31.PXH4
public import T31.Harmonic5
public import T31.Receipt31

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Receipt31
open T31 T31.Slip T31.Census T31.CaseGeometry T31.Rims T31.Assembly
noncomputable section

noncomputable def baseOf (key : ℕ) : ℤ := if key<1024 then 7612915319709 else 7627338256546
noncomputable def table (key : ℕ) := if key<1024 then Harmonic4.tab else Harmonic5.tab
theorem baseline (key : ℕ) : (baseOf key:ℝ) = 2*Fix.sc*(table key).p.base := by
  unfold baseOf table
  split_ifs
  · simpa only [Int.cast_ofNat] using Harmonic4.base
  · simpa only [Int.cast_ofNat] using Harmonic5.base
theorem correct (key : ℕ) : (table key).p.Valid := by
  unfold table
  split_ifs
  · exact Harmonic4.valid
  · exact Harmonic5.valid

noncomputable def standard (s : Approved) := decide (s.val.base = baseOf s.val.key)
theorem main_prices : main.all standard = true := by decide +kernel
theorem others : unshifted.all standard = true := by decide +kernel
theorem switches : sw.all standard = true := by decide +kernel
variable {Y : Config} {A : Faceted Y} {s : Approved}

/-- The P13 side of the connection. In particular neither an analytic
price inequality nor a rounding or redistribution bound is a field. -/
structure Faces (A : Faceted Y) (s : Approved) (p : T31.Label → ℕ) where
  args : Proposal
  lib : Axes.Library
  tabs : Words.Tables
  check : lib.check = true
  done : Safe tabs
  labels : ∀ i, ∃ w, posted s.val.words w ∧ s.val.Match A i w ∧ p i = s.val.fee w ∧
    ∃ r y x, lib.Reads A tabs (args.plan A (table s.val.key)) i r y x ∧
      score w = Slip.credit r

noncomputable def book {p : T31.Label → ℕ} (a : standard s = true) (x : Faces A s p) : s.val.Reads A p where
  plan := x.args.plan A (table s.val.key)
  lib := x.lib
  tables := x.tabs
  valid := x.args.sound A _ (correct _)
  check := x.check
  done := x.done
  base := by
    have e : s.val.base = baseOf s.val.key := of_decide_eq_true a
    rw [e]
    exact (baseline _).le
  atStar := x.labels

noncomputable def Covered (A : Faceted Y) :=
  ∀ s ∈ main, s.val.key=index A → s.val.net<0 → ∃ p, Nonempty (Faces A s p)
theorem exclude (h : Covered A) : Exclusions A main := by
  intro s l k n
  obtain ⟨p,⟨d⟩⟩ := h _ l k n
  exact ⟨p,⟨book (List.all_eq_true.mp main_prices _ l) d⟩⟩
theorem countClasses (h : ∀ {Y : Config} (A : Faceted Y), Actual A → Covered A) : Counts := by
  intro Y A act
  exact Slip.receipts act.ready act.minimal act.max act.eight aligned (exclude (h A act))
end
end Receipt31

-- The local theorem audit includes private lemmas.
