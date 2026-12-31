module
public import T31.R6.Stars

@[expose] public section
namespace T31.Rims
open CaseGeometry Face Finset Assembly
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

structure Nine (P : Plane) (r : Line) : Prop where
  caps : P.cap = 1 ∧ r.min = 1
  totals : P.Totals r
  sectors : P.sectors
  four : P.Words r 0 4
  five : P.Words r 1 5
  six : P.Words r 2 6
  seven : P.High r 3 7
  nine : P.High r 4 9
structure Many (P : Plane) (r : Line) : Prop where
  totals : P.Totals r
  sectors : P.sectors
  four : P.Words r 0 4
  five : P.Words r 1 5
  six : P.Words r 2 6
  seven : P.Words r 3 7
  eight : P.Words r 4 8

def Faces (P : Plane) := ∃ p u, P.Continuous p u
variable {P : Plane} {r : Line}
theorem at_most_eight (f : Faces P) (h : Nine P r) : P11 := by
  intro Y A hy b g z
  by_contra! hz
  let c (i : Label) := if i=z then 4 else min (deg A i - 4) 3
  have num : count c = 1 := by
    unfold count
    have e (i : Label) : mark (c i) = if i=z then 1 else 0 := by
      unfold mark c
      split <;> simp
      omega
    simp [e]
  have low (i) : 4 ≤ deg A i := g.four i
  have co : Coloring A c P.cap := by
    refine ⟨fun i => ?_,?_,by rw [num,h.caps.1]⟩
    · unfold c;split <;> omega
    · intro i j e
      have n : deg A i = 4 → deg A j ≠ 4 := g.independent _ _ e
      have li := low i
      have lj := low j
      unfold c
      split_ifs <;> omega
  obtain ⟨p,u,cont⟩ := f
  apply Plane.exclude hy g b co (by rw [h.caps.2,num]) cont h.sectors _ h.totals
  intro i
  by_cases iz : i = z
  · subst i
    rw [show c z = 4 by simp [c]]
    exact .inr ⟨9,hz,h.nine⟩
  rw [show c i = min (deg A i - 4) 3 by simp [c,iz]]
  have lo := low i
  by_cases hi : 7 ≤ deg A i
  · rw [show min (deg A i - 4) 3 = 3 by omega]
    exact .inr ⟨7,hi,h.seven⟩
  left
  interval_cases deg A i
  · exact h.four
  · exact h.five
  · exact h.six

theorem mark_count (u : Label → ℕ) :
    count (fun i => u i - 4) = (univ.filter (fun i => u i = 8)).card := by
  have e (i : Label) : mark (u i - 4) = if u i = 8 then 1 else 0 := by
    unfold mark
    split_ifs <;> omega
  unfold count
  simp_rw [e]
  simp

theorem many_word (h : Many P r) (d : ℕ) (lo : 4 ≤ d) (hi : d ≤ 8) :
    P.Bill r (d-4) d := by
  left
  interval_cases d
  · exact h.four
  · exact h.five
  · exact h.six
  · exact h.seven
  · exact h.eight

theorem many (f : Faces P) (h : Many P r) {Y : Config} (A : Faceted Y)
    (hy : minimizes Y) (b : Bounds31 Y) (g : Ready31 A) (hi : ∀ i, deg A i ≤ 8)
    (lo : r.min ≤ (eight A).card) (top : (eight A).card ≤ P.cap) : False := by
  let c (i : Label) := deg A i - 4
  have low (i) : 4 ≤ deg A i := g.four i
  have num : count c = (eight A).card := mark_count (deg A)
  have co : Coloring A c P.cap := by
    refine ⟨fun i => ?_,?_,le_trans (le_of_eq num) top⟩
    · have := hi i; unfold c; omega
    · intro i j e
      have n : deg A i = 4 → deg A j ≠ 4 := g.independent _ _ e
      have li := low i
      have lj := low j
      unfold c
      omega
  obtain ⟨p,u,cont⟩ := f
  have ok : r.min ≤ count c := le_trans lo (le_of_eq num.symm)
  refine Plane.exclude hy g b co ok cont h.sectors ?_ h.totals
  exact fun i => many_word h (deg A i) (low i) (hi i)

theorem at_most_one {Q : Plane} {s : Line}
    (fp : Faces P) (hp : Many P r) (cap₂ : P.cap = 2 ∧ r.min = 2)
    (fq : Faces Q) (hq : Many Q s) (cap₃ : Q.cap = 31 ∧ s.min = 3) : P12 := by
  intro Y A hy b g hi
  by_contra! h
  by_cases z : (eight A).card ≤ 2
  · exact many fp hp A hy b g hi (by rw [cap₂.2];omega) (by rwa [cap₂.1])
  have card : (univ : Finset Label).card = 31 := by simp [Label]
  exact many fq hq A hy b g hi (by rw [cap₃.2];omega)
    (by rw [cap₃.1,← card];exact card_le_univ _)

end
end T31.Rims
