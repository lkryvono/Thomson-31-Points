module
meta import T31Reader
public import T31.Before
public import T31.Post

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

theorem keptFits {u : State31} {w : Nat} (q : ∀ j, j<31 → FitsWord w (rows u j))
    (l4 : FitsWord w u.l4) (l5 : FitsWord w u.l5) (l6 : FitsWord w u.l6)
    (l7 : FitsWord w u.l7) (f : FitsWord w u.paid) (p : FitsWord w u.dying) : Fits w u := by
  constructor
  · intro c k
    apply noHigh
    cases c
    · exact q 0 (by decide)
    · exact q 1 (by decide)
    · exact q 2 (by decide)
    · exact q 3 (by decide)
    · exact q 4 (by decide)
    · exact q 5 (by decide)
    · exact q 6 (by decide)
    · exact q 7 (by decide)
    · exact q 8 (by decide)
    · exact q 9 (by decide)
    · exact q 10 (by decide)
    · exact q 11 (by decide)
    · exact q 12 (by decide)
    · exact q 13 (by decide)
    · exact q 14 (by decide)
    · exact q 15 (by decide)
    · exact q 16 (by decide)
    · exact q 17 (by decide)
    · exact q 18 (by decide)
    · exact q 19 (by decide)
    · exact q 20 (by decide)
    · exact q 21 (by decide)
    · exact q 22 (by decide)
    · exact q 23 (by decide)
    · exact q 24 (by decide)
    · exact q 25 (by decide)
    · exact q 26 (by decide)
    · exact q 27 (by decide)
    · exact q 28 (by decide)
    · exact q 29 (by decide)
    · exact q 30 (by decide)
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact l4
    · exact l5
    · exact l6
    · exact l7
    · contradiction
    · contradiction
  · intro fold i h
    have sm : FitsWord w (marked fold u) := by cases fold;exact p;exact f
    by_cases q : i<w
    · exact q
    have e := h 0 (by decide)
    rw [noHigh sm (by omega)] at e
    contradiction

theorem fitsOfExtra {u : State31} {d : Edit} {t : Tables31} {code : Nat}
    (m : FitsInput d) (q : ∀ j, j<31 → rows u j = d.put j)
    (post : extra u = extras d t code) : Fits d.w u := by
  have lab := (m.finish t).lab
  have qq : ∀ j, j<31 → FitsWord d.w (rows u j) := by
    intro j hj
    rw [q j hj]
    exact m.put j
  refine keptFits qq ?_ ?_ ?_ ?_ ?_ ?_
  · change FitsWord d.w (extra u).l4
    rw [post]
    exact lab 4
  · change FitsWord d.w (extra u).l5
    rw [post]
    exact lab 5
  · change FitsWord d.w (extra u).l6
    rw [post]
    exact lab 6
  · change FitsWord d.w (extra u).l7
    rw [post]
    exact lab 7
  · change FitsWord d.w (extra u).paid
    rw [post]
    exact fitSpray d.w code 4
  · change FitsWord d.w (extra u).dying
    rw [post]
    exact fitSpray d.w code 5

theorem checkedFits {t : Tables31} {d : Data31} {b : Size31}
    (ok : check31 t b d = 0) : FitsAll t d b.levels := by
  intro n hn
  let s := levels31 t d n
  obtain ⟨good,cl⟩ := cleanBefore ok hn
  have q (j : Nat) (hj : j<31) : rows (output t s) j = (edit t s).put j :=
    putSig t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ rfl j hj
  exact fitsOfExtra (inputFits good cl) q (postOutput t s)

end
end T31.Search.Packed
