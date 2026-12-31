module
public import T31.SlipList
public import T31.AltLower

@[expose] public section
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace T31.Slip
open CaseGeometry Face Rims Finset Assembly Census Redis Words Ledger15
noncomputable section

/-- Both ways of validating the same trace. An optimized page reuses a
sorted or parent check and the unmodified page keeps its own test. -/
def Reusable (j : Job) : Prop :=
  let d := j.trade
  mix d.J d.K j.U (Speed.G.byRow d.P) d.a d.u d.v d.y d.tax = true ∧
  21*(Speed.mx (point d.a j.z) d.y-Speed.mn (point d.a j.z) d.y) ≤ 2*d.tax ∧
  Sorted.Complete d.xs (mat d.J j.b j.i) ∧ Sorted.Complete d.ys (mat d.K j.b j.i)

def Safe (d : Tables) : Prop :=
  (∀ j ∈ d.jobs, j.check = true ∨ Reusable j) ∧ ∀ r ∈ d.rings, r.check = true
theorem safe {d : Tables} (h : d.check = true) : Safe d := by
  simp only [Tables.check,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨fun j m => .inl (h.1 j m),h.2⟩

variable {Y : Config} {A : Faceted Y}
/-- Use the unrounded credit. One ring can then serve many different
classes with different degree minima, even when the division leaves a
remainder in the original example. -/
def credit (r : Ring) : ℤ := r.bare + (r.V:ℤ) - Speed.G.H
def exactRing (r : Ring) := {r with v := 0, low := credit r}
theorem at_exact {r : Ring} (h : r.check=true) : (exactRing r).check=true := by
  rw [Ring.check,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,by simp [exactRing,credit]⟩

theorem payment {c : Axes.Library} {d : Tables} {P : Words.Plan} {u : T31.Label}
    {r : Ring} {v : ℕ → T31.Label} {x : ℕ → ℕ}
    (l : c.check = true) (h : c.Reads A d P u r v x) (g : Ready31 A) (z : Safe d) :
    (credit r:ℝ) ≤ P.bill A u := by
  have eq : (credit r:ℝ) = 10*((exactRing r).v:ℝ)+(exactRing r).low := by simp [exactRing]
  rw [eq]
  apply (exactRing r).word (at_exact (z.2 r h.listed)) g (v:=v) (x:=x)
  refine ⟨h.wheel,h.length,h.bins,h.wrap,h.bare,?_⟩
  intro t ht j hj
  obtain ⟨a,k,m,n,e,w⟩ := h.data t ht j hj
  have b : x (j+1)<48 := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with f|f
    · change j+1=r.n+2 at f
      rw [f,h.wrap]
      exact h.bins 0 (by omega)
    · exact h.bins _ f
  rcases z.1 _ k with ok|⟨ok,o,s,p⟩
  · exact a.sound g (h.bins _ hj) b ok (c.covered l m) (c.covered l n) e w
  · exact Sorted.trade a g (h.bins _ hj) b ok o s p ⟨c.covered l m,c.covered l n,e,w⟩

def supports (d : Data) (k : ℕ) :=
  (List.range 5).all fun j => decide (Ledger15.multiplicity k j ≤ d.cap j ∧
    (0 < Ledger15.multiplicity k j → j < d.K))

structure Sheet where
  key : ℕ
  base : ℤ
  low : ℕ → ℤ
  gross : ℤ
  net : ℤ
  words : Blocks
  shift : Option Data

namespace Sheet
variable (s : Sheet)
def fee (w : ℕ) := match s.shift with
  | none => raw w
  | some _ => charge w
def test := match s.shift with
  | none => pay s.low
  | some d => shifted d s.low
def Budget : Prop :=
  2*3855308390000 ≤ s.base + 2*bill s.key s.low + 20*s.gross
def Change : Prop := match s.shift with
  | none => s.gross = s.net
  | some d => d.check = true ∧ supports d s.key = true ∧ s.gross - bill s.key d.low = s.net
structure Verified : Prop where
  funds : s.Budget
  changes : s.Change
  slips : s.words.all (holds s.test) = true

/-- A direct credit only needs its central colour once its P13 score
has been linked. The shift uses the oriented wheel, including wraparound. -/
def Match (A : Faceted Y) (i : T31.Label) (w : ℕ) :=
  center w = color A i ∧ (s.shift ≠ none → ∃ v, Seen A i w v)

/-- All arithmetic on s is checked by Verified. Only access to a P13
score and to an actual word in this specific block remains external. -/
structure Reads (A : Faceted Y) (p : T31.Label → ℕ) where
  plan : Words.Plan
  lib : Axes.Library
  tables : Tables
  valid : plan.Valid A
  check : lib.check = true
  done : Safe tables
  base : (s.base:ℝ) ≤ 2*Fix.sc*plan.p.base
  atStar : ∀ i, ∃ w, posted s.words w ∧ s.Match A i w ∧ p i = s.fee w ∧
    ∃ r y x, lib.Reads A tables plan i r y x ∧ score w = credit r

variable {s : Sheet} {p : T31.Label → ℕ}
theorem paid (h : s.Verified) {w : ℕ} (a : posted s.words w) :
    10*(raw w:ℤ)+s.low (center w) ≤ score w := by
  have v := any_word h.slips a
  unfold test at v
  cases t : s.shift <;> rw [t] at v <;> simp only [shifted,pay,Bool.and_eq_true,decide_eq_true_eq] at v
  · exact v
  · exact v.1

theorem limit (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (k : s.key=index A) (ok : s.Verified) (t : s.Reads A p) :
    (∑ i, (p i:ℤ)) ≤ s.net := by
  choose w a b c r y x u e using t.atStar
  have step (i) : 10*(raw (w i):ℝ) + (s.low (color A i):ℝ) ≤ t.plan.bill A i := by
    apply le_trans _ (payment t.check (u i) g t.done)
    have z := paid ok (a i)
    rw [(b i).1,e i] at z
    exact_mod_cast z
  have f := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [sum_add_distrib,← mul_sum] at f
  have z := ok.funds
  unfold Budget at z
  rw [k,billed g hi lo] at z
  have r1 := Int.cast_le (R:=ℝ) |>.mpr z
  push_cast at r1
  have r2 := (Words.Plan.hull g t.valid).trans (Words.Plan.ceiling hy)
  unfold Words.Plan.upper at r2
  have r3 : (∑ i, (raw (w i):ℝ)) ≤ (s.gross:ℝ) := by
    linarith only [r1,r2,f,t.base]
  have r4 : (∑ i, (raw (w i):ℤ)) ≤ s.gross := by exact_mod_cast r3
  have ch := ok.changes
  unfold Change at ch
  unfold fee at c
  cases m : s.shift with
  | none =>
    simp only [m] at ch c
    simp only [c]
    exact r4.trans_eq ch
  | some d =>
    simp only [m] at ch c
    obtain ⟨proof,allow,last⟩ := ch
    simp only [supports,List.all_eq_true,List.mem_range,decide_eq_true_eq,k] at allow
    have pr := (palette_color g hi lo).range
    have pal : d.Palette A (color A) 1 := by
      refine ⟨palette_color g hi lo,fun i => (allow _ (pr i)).2 (at_i g hi lo i),?_⟩
      intro j
      by_cases q : j<5
      · have d0 := (allow j q).1
        rwa [counts_eq g hi lo _ q] at d0
      · have z0 (i) : j ≠ color A i := by have := pr i; omega
        simp [mult,one,z0]
    rw [k,billed g hi lo] at last
    apply le_trans _ ((Data.at_most (raw:=fun i => raw (w i)) g pal proof r4).trans_eq last)
    apply sum_le_sum
    intro i _
    have good := any_word ok.slips (a i)
    simp only [test,m] at good
    rw [c i]
    obtain ⟨_,see⟩ := (b i).2 (by rw [m]; simp)
    exact le_sub_iff_add_le.mpr (shift_at good see).2
end Sheet
end
end T31.Slip

-- The local theorem audit includes private lemmas.
