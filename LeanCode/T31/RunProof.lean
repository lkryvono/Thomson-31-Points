module
meta import T31Reader
public import T31.Atlas
public import T31.Payments

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

def runFrom (t : Tables31) (s : Run31) (n : Nat) :=
  Nat.rec (motive := fun _ => Run31) s (fun _ x => step31 t x) n

def Denied (P : Meaning) (s : Run31) :=
  ∀ fold p, Receipt fold p s.archive → ¬P p

def Good (P : Meaning) (s : Run31) :=
  Clean s.frontier ∧ Tidy s.frontier ∧ (Denied P s → Subsumes P s.frontier)

variable {t : Tables31} {s : Run31} {Ω : Family} {b : Size31} {d : Data31}

theorem oneFits (ok : (output t s).bad=0) (cl : Clean (startsOf s)) :
    Fits (hintsOf s.tape).width (output t s) := by
  have tr := fill_ok (startsOf s) (Words.rep (hintsOf s.tape).width) (spreadCount s.tape)
  have ck : (beforeBranch s).bad = 0 :=
    branch_sticky t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ ok
  have q (j : Nat) (hj : j<31) : rows (output t s) j = (edit t s).put j :=
    putSig t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ rfl j hj
  exact fitsOfExtra (inputFits ok ((tr ck).2 cl).1) q (postOutput t s)

theorem oneLevel (atlas : Atlas t Ω) (ok : (step31 t s).frontier.bad=0)
    (inv : Good (Models t Ω) s) : Good (Models t Ω) (step31 t s) := by
  obtain ⟨_,out,clean⟩ := layerOK ok
  have old := clean inv.1
  have fits := oneFits out old
  refine ⟨((after_tracks t s ok).2 (cleanTrim _)).1,tidyStep out inv.2.1,?_⟩
  intro denied
  have parent := inv.2.2 (fun f p seen => denied f p (bookOld fits seen))
  have one := branchCover out old (atlas.chooses out) (atlas.applies out inv.2.1)
  have no (f : Bool) : NoPayment (Models t Ω) (output t s) (marked f (output t s)) :=
    fun i m live => denied f _ (bookNew s.archive fits live) m
  exact (propagate ok one (no true) (no false)).2 parent

theorem replay (atlas : Atlas t Ω) (n slots : Nat)
    (ok : end31 (runFrom t s n) slots=0) (tidy : Tidy s.frontier)
    (paid : Denied (Models t Ω) (runFrom t s n)) :
    ¬ Subsumes (Models t Ω) s.frontier := by
  intro root
  have inv : ∀ k, (runFrom t s k).frontier.bad=0 → Good (Models t Ω) (runFrom t s k) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨root.1,tidy,fun _ => root⟩
    | succ k ih =>
      intro e
      exact oneLevel (s:=runFrom t s k) atlas e
        (ih (layerOK (s:=runFrom t s k) (t:=t) e).1)
  have last : (runFrom t s n).frontier.active = 0 ∧ (runFrom t s n).frontier.bad = 0 :=
    Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp ok).1
  obtain ⟨_,i,live,_⟩ := (inv n last.2).2.2 paid
  have impossible := live 0 (by decide)
  rw [last.1,Nat.zero_testBit] at impossible
  contradiction

end
end T31.Search.Packed
