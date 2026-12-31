module
meta import T31Reader
public import T31.StarStrip

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {s : Run31} {t : Tables31} {b : Size31} {d : Data31}
theorem base : Strip (root31 0) := by
  constructor
  · have z : ∀ i : Fin 31, col (root31 0) (qCol i)=0 := by decide +kernel
    intro c hc
    rw [z ⟨c,hc⟩]
    exact Clear.zero
  · exact fun _ _ _ i => Nat.zero_testBit _

theorem Strip.booked {x y : State31} (a : Strip x) (q : Strip y) (n : Nat) :
    Strip (book x y n) := by
  constructor
  · intro j hj
    have e : ∀ i : Fin 31, keep (qCol i.val)=true := by decide +kernel
    rw [bookCol _ _ _ _ (e ⟨j,hj⟩),combine,comboWidth]
    exact ((a.1 _ hj).shiftL _ (by decide)).join (q.1 _ hj)
  · intro j lo hi
    change BlankAt j (combine x.lane y.lane n)
    rw [combine,comboWidth]
    exact ((a.2 j lo hi).shiftL _ hi).join (q.2 _ lo hi)

theorem lowLane (w : Nat) {j : Nat} (lo : 2≤j) (hi : j<32) :
    BlankAt j (ones31 w*3) := by
  intro i
  by_cases q : i<w
  · rw [repeatBit q hi (by decide)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3<2^2)
      (Nat.pow_le_pow_right (by decide) lo))
  exact noHigh (repeatSmall w (by decide : 3<4294967296)) (by omega)

theorem outputStrip (ok : (output t s).bad=0) (cl : Clean (startsOf s)) :
    Strip (output t s) := by
  let z := hintsOf s.tape
  let d := edit t s
  constructor
  · have ck : (beforeBranch s).bad = 0 :=
      branch_sticky t (beforeBranch s) z ⟨(startsOf s).active,0⟩ ok
    have tr := fill_ok (startsOf s) (Words.rep z.width) (spreadCount s.tape)
    have fd := inputFits ok ((tr ck).2 cl).1
    have sm := compiled t (beforeBranch s) z ⟨(startsOf s).active,0⟩ rfl ok
    intro j hj
    have u : rows (output t s) j = d.put j :=
      putSig t (beforeBranch s) z ⟨(startsOf s).active,0⟩ rfl j hj
    rw [rows,if_pos hj] at u
    rw [u]
    have sc : Small d.w d.c := (clearC ok).small _
    have good : Small d.w (d.put j) :=
      lowOr (lowOr (lowOr (rowsLow (reset ok) _ hj) (lowAndR _ sm.2.1))
        (lowAndR _ sc)) (lowAndR _ sm.1)
    exact Clear.ofBound good (fd.put j)
  · intro j lo hi
    have eq : (output t s).lane = (z.code >>> 6) &&& (ones31 z.width * 3) :=
      congrArg Extras.lane (postOutput t s)
    rw [eq]
    exact BlankAt.right _ (lowLane _ lo hi)

theorem replayStrip (n : Nat) (ok : (runFrom t s n).frontier.bad=0)
    (cl : Clean s.frontier) (start : Strip s.archive) :
    Clean (runFrom t s n).frontier ∧ Strip (runFrom t s n).archive := by
  induction n with
  | zero => exact ⟨cl,start⟩
  | succ n ih =>
    let r := runFrom t s n
    obtain ⟨old,out,move⟩ := layerOK (t:=t) (s:=r) ok
    obtain ⟨clean,strip⟩ := ih old
    refine ⟨((after_tracks t r ok).2 (cleanTrim _)).1,?_⟩
    exact strip.booked (outputStrip out (move clean)) (hintsOf r.tape).width

theorem endStrip {n slots : Nat} (ok : end31 (runFrom t s n) slots=0)
    (cl : Clean s.frontier) (start : Strip s.archive) :
    Strip (grouped (runFrom t s n) b d) := by
  have yes : (runFrom t s n).frontier.bad=0 := rightZero (leftZero ok)
  exact ((replayStrip n yes cl start).2.save.down _ _ _).up _ _ _
end
end T31.Search.Packed.Star
