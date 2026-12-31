module
public import T31.ReadWage

@[expose] public section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open T31
open T31.Words T31.CaseGeometry T31.Face T31.Slip T31.Assembly T31.Rims T31.Census T31.Redis Ledger15 Finset
namespace G16.Production
noncomputable section
open Orbit T31.Slip.Sheet
variable {Y : Config} {A : Faceted Y} {p : T31.Label → ℕ}
    {s : Sheet} {pool : Pool} {x : Group} {b : Radials} {d : Stock}

/-- Geometric access is separated from the checked DP and credit comparison.
The chosen word and the concrete DP read must agree in at least one orientation. -/
structure Reads (b : Radials) (d : Stock) (pool : Pool) (x : Group) (s : Sheet)
    (A : Faceted Y) (p : T31.Label → ℕ) where
  plan : Words.Plan
  valid : plan.Valid A
  base : (s.base:ℝ) ≤ 2*Fix.sc*plan.p.base
  atStar : ∀ i, ∃ w, posted s.words w ∧ s.Match A i w ∧ p i = s.fee w ∧
    ∀ j, j<pool.size → pool.matching j w = true → ∀ u, Accepted d u →
      ∀ opts, (x j).check opts = true → ∃ v y, Guide b d u A plan i (x j) v y opts

theorem limit (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (k : s.key=index A) (ok : s.Verified)
    (tiles : Sound d) (rad : Paid b) (dp : pool.Tied x 0 pool.size)
    (linked : Links pool s.words) (t : Reads b d pool x s A p) :
    (∑ i, (p i:ℤ)) ≤ s.net := by
  obtain ⟨env,accept⟩ := available tiles
  choose w a b c r using t.atStar
  have step (i) : 10*(raw (w i):ℝ) + (s.low (color A i):ℝ) ≤ t.plan.bill A i := by
    obtain ⟨j,hj,m,⟨opts,check⟩,le⟩ := quote dp ok linked (a i)
    obtain ⟨v,y,see⟩ := r i j hj m env accept opts check
    rw [(b i).1] at le
    exact credit rad accept g check see le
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
  unfold Sheet.fee at c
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
end
end G16.Production

-- The local theorem audit includes private lemmas.
