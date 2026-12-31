module
public import T31.TwoNode
public import T31.TwoStrip

@[expose] public section

namespace T31.Two
private theorem ysum_rows (X : ℤ) (D : Node) (rows : List ℕ)
    (ps : List Poly) (u v : List PK) : ysum X {D with rl := rows} ps u v = ysum X D ps u v := by
  induction ps generalizing u v with
  | nil => rfl
  | cons p ps ih => rw [ysum, ysum, ih]; rfl

private theorem freeQ_rows (D : Node) (rows : List ℕ) :
    freeQ {D with rl := rows} = freeQ D := by
  have h : shiftQ {D with rl := rows} = shiftQ D := by
    funext ps
    unfold shiftQ
    rw [ysum_rows _ D]
  unfold freeQ
  rw [h] <;> rfl

theorem NodeOK.stripped {D : Node} {ss : List Strip} (h : stripOK D ss = true) : NodeOK D := by
  simp only [stripOK,Bool.and_eq_true] at h
  obtain ⟨geo,free,cover⟩ := h
  refine ⟨geo,free,?_⟩
  intro r x r0 r1 x0 x1 disc
  generalize D.xc = a at x0 cover
  induction ss generalizing a with
  | nil =>
    simp only [strips,Nat.ble_eq] at cover
    have := Nat.cast_le (α := ℝ) |>.mpr cover
    exact (x1.not_ge (this.trans x0)).elim
  | cons s rest ih =>
    simp only [strips,Bool.and_eq_true,Nat.ble_eq] at cover
    obtain ⟨vr,good,next⟩ := cover
    rcases lt_or_ge (D.e * x) ((lastN a s.cols : ℕ) : ℝ) with hx | hx
    · have h := (part_sound good).2.2 r x r0 (r1.trans_le (Nat.cast_le.mpr vr)) x0 hx disc
      rw [freeQ_rows] at h
      exact h
    · exact ih _ hx next
end T31.Two

-- The local theorem audit includes private lemmas.
