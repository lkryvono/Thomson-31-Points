module
meta import T31Reader
public import T31.Relay

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Relay
noncomputable section

def extras (t : Tables31) (s : Run31) (n : Nat) : Side :=
  Nat.rec (motive := fun _ => Side) ⟨0,0,0,0,0⟩ (fun k side =>
    let r := runFrom t s k
    add side (output t r) (hintsOf r.tape).width) n

def recoverSide (t : Tables31) (s : Run31) (n : Nat) : Run31 :=
  let r := runFrom t s n
  {r with archive := join r.archive (extras t s n)}

def Shift (P : Meaning) (s : Run31) (aux : Side) :=
  Clean s.frontier ∧ Tidy s.frontier ∧
  ((∀ p, Receipt false p s.archive → ¬P p) →
    (∀ p, Item p (join s.archive aux) → ¬P p) → Subsumes P s.frontier)

variable {t : Tables31} {s : Run31} {Ω : Family} {b : Size31} {d : Data31}
  {aux : Side} {n i : Nat} {row : Row}

theorem shift (atlas : Atlas t Ω) (ok : (step31 t s).frontier.bad=0)
    (inv : Shift (Models t Ω) s aux) :
    Shift (Models t Ω) (step31 t s) (add aux (output t s) (hintsOf s.tape).width) := by
  obtain ⟨_,out,clean⟩ := layerOK ok
  have old := clean inv.1
  have fits := oneFits out old
  refine ⟨((after_tracks t s ok).2 (cleanTrim _)).1,tidyStep out inv.2.1,?_⟩
  intro noStar noMap
  have parent := inv.2.2 (fun p seen => noStar p (bookOld fits seen))
    (fun p seen => noMap p (retain fits seen))
  have one := branchCover out old (atlas.chooses out) (atlas.applies out inv.2.1)
  apply (propagate ok one ?_ ?_).2 parent
  · exact fun i e live => noMap _ (enter s.archive aux fits live) e
  · exact fun i e live => noStar _ (bookNew (fold:=false) s.archive fits live) e

theorem deny (atlas : Atlas t Ω)
    (prices : ∀ T v, Ω T v → Proper T t v → Star.Rotation T ∧ Star.PriceOK t T b d)
    (ok : Star.billEnd t b d (runFrom t s b.levels)=0)
    (start : Star.Strip s.archive) (tidy : Tidy s.frontier)
    (none : ∀ p, Item p (recoverSide t s b.levels).archive → ¬Models t Ω p) :
    ¬ Subsumes (Models t Ω) s.frontier := by
  intro root
  obtain ⟨last,bill⟩ := Nat.or_eq_zero_iff.mp ok
  have inv : ∀ k, (runFrom t s k).frontier.bad=0 →
      Shift (Models t Ω) (runFrom t s k) (extras t s k) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨root.1,tidy,fun _ _ => root⟩
    | succ k ih =>
      intro e
      exact shift (s:=runFrom t s k) atlas e
        (ih (layerOK (s:=runFrom t s k) (t:=t) e).1)
  obtain ⟨empty,passed⟩ := Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp last).1
  have noStar : ∀ p, Receipt false p (runFrom t s b.levels).archive → ¬Models t Ω p := by
    rintro p seen ⟨T,v,h,proper,e,_⟩
    obtain ⟨law,budget⟩ := prices T v h proper
    exact Star.noStar bill (Star.endStrip last root.1 start) seen e proper law budget
  obtain ⟨_,i,live,_⟩ := (inv b.levels passed).2.2 noStar none
  have impossible := live 0 (by decide)
  rw [empty,Nat.zero_testBit] at impossible
  contradiction

theorem follow {u : State31} (it : Item row s.archive) (tr : Tracks (take true s.archive) u)
    (ok : u.bad=0) : ∃ k, Live u.active k ∧ row=payload u k := by
  obtain ⟨i,h,rfl⟩ := it
  have live : Live (take true s.archive).active i := h
  obtain ⟨k,live',eq⟩ := ((tr ok).2 (takeClean _ _)).2 i live
  refine ⟨k,live',Eq.trans (payloadExt ?_) (payload_same eq)⟩
  intro c hc j hj
  rw [takeCol,Nat.testBit_and,show marked true s.archive=s.archive.paid from rfl,
    h j hj,Bool.true_and]
  cases c <;> first | contradiction | rfl

end
end T31.Search.Packed.Relay
