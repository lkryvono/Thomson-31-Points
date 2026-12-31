module
meta import T31Reader
public import T31.Residual

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace T31.Search
open Words

abbrev Bits := Fin 32 → Bool
abbrev Row := Col → Bits
abbrev Edge := Bits × Bits × Bits

def bitsAt (x i : Nat) : Bits := fun j => x.testBit (32*i+j.val)
def EdgeAt (a b r i : Nat) : Edge := (bitsAt a i,bitsAt b i,bitsAt r i)

theorem bitsSame {x i y j : Nat} (h : sameSlot x i y j) : bitsAt x i = bitsAt y j :=
  funext (fun z => h z.val z.isLt)

noncomputable section

def edge (t : Tables31) (s : Run31) (i : Nat) : Edge :=
  let h := hintsOf s.tape
  EdgeAt (leftEnd31 t (beforeBranch s) h ⟨(startsOf s).active,0⟩) h.b (hole h.width h.code) i
def allowedAt (t : Tables31) (s : Run31) (i j : Nat) :=
  (options31 t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩).testBit (32*i+j) = true
def pickedAt (s : Run31) (i j : Nat) :=
  let h := hintsOf s.tape
  (chosen h.width h.todo).testBit (32*i+j) = true

theorem pairEq {A B : Type} {a b : A} {c d : B} (h : a = b) (h' : c = d) :
    (a,c) = (b,d) := by rw [h,h']

theorem reach (t : Tables31) (s : Run31) (ok : (output t s).bad = 0)
    (clean : Clean (startsOf s)) {i j : Nat} (anchor : Live (startsOf s).active i)
    (hj : j < 31) (option : allowedAt t s i j) :
    ∃ k, i ≤ k ∧ k < (hintsOf s.tape).width ∧ pickedAt s k j ∧
      payload (beforeBranch s) i = payload (beforeBranch s) k ∧ edge t s i = edge t s k := by
  let h := hintsOf s.tape
  let y := beforeBranch s
  let x := startsOf s
  have C : Controls t y h ⟨x.active,0⟩ := controls_ok _ _ _ _ rfl ok
  have here : Live y.active i ∧ Same x i y i :=
    fill_fixed x (rep h.width) (spreadCount s.tape) i anchor
  have iw : i < h.width := inside (show Live (rep h.width) i from C.active ▸ here.1)
  obtain ⟨k,le,lt,hit,gap⟩ := C.choiceAppears anchor iw hj option
  have same : Same x i y k := sameRun (n:=spreadCount s.tape) clean anchor le lt gap C.active
  refine ⟨k,le,lt,hit,(payload_same here.2).symm.trans (payload_same same),?_⟩
  suffices ∀ z, i ≤ z → z ≤ k → edge t s i = edge t s z from this k le (Nat.le_refl k)
  intro z
  induction z with
  | zero =>
    intro h _
    rw [show i = 0 by omega]
  | succ z ih =>
    intro first last
    by_cases q : i = z+1
    · rw [q]
    have e := ih (by omega) (by omega)
    obtain ⟨b,r,a⟩ := C.sameEdgeStep (Nat.lt_of_le_of_lt last lt) (gap _ (by omega) last)
    exact e.trans (pairEq (bitsSame a) (pairEq (bitsSame b) (bitsSame r)))

-- This branch predicate makes no statement about a search tree. It only
-- concerns scalar meaning of a parent and one chosen face.
abbrev Compatible := Row → Edge → Nat → Prop
def Candidate (P : Meaning) (R : Compatible) (t : Tables31) (s : Run31) : Prop :=
  ∀ i, Live (startsOf s).active i → P (payload (beforeBranch s) i) →
    ∃ j, j < 31 ∧ R (payload (beforeBranch s) i) (edge t s i) j ∧ allowedAt t s i j
def ApplyOne (P : Meaning) (R : Compatible) (t : Tables31) (s : Run31) : Prop :=
  ∀ i j, i < (hintsOf s.tape).width → j < 31 → P (payload (beforeBranch s) i) →
    R (payload (beforeBranch s) i) (edge t s i) j → pickedAt s i j →
    let z := output t s
    P (payload z i) ∧ (Live z.active i ∨ Live z.paid i ∨ Live z.dying i)

theorem branchCover {t : Tables31} {s : Run31} {P : Meaning} {R : Compatible}
    (ok : (output t s).bad = 0) (clean : Clean (startsOf s)) (choose : Candidate P R t s)
    (use : ApplyOne P R t s) : LocalCover P s (output t s) := by
  intro i hi real
  obtain ⟨j,hj,hcompat,hlegal⟩ := choose i hi real
  obtain ⟨k,_,kw,hit,parent,ed⟩ := reach t s ok clean hi hj hlegal
  rw [parent,ed] at hcompat
  exact ⟨k,use k j kw hj (parent ▸ real) hcompat hit⟩

theorem layerOK {t : Tables31} {s : Run31} (ok : (step31 t s).frontier.bad = 0) :
    s.frontier.bad = 0 ∧ (output t s).bad = 0 ∧
      (Clean s.frontier → Clean (startsOf s)) := by
  have ok₁ : (output t s).bad = 0 := ((after_tracks t s) ok).1
  have ok₂ : (startsOf s).bad = 0 :=
    (fill_ok (startsOf s) (rep (hintsOf s.tape).width) (spreadCount s.tape)
      (branch_sticky t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ ok₁)).1
  exact ⟨(before_tracks s ok₂).1, ok₁, fun cl => ((before_tracks s ok₂).2 cl).1⟩

theorem replaySound (P : Meaning) (R : Compatible) (t : Tables31) (b : Size31) (d : Data31)
    (ok : check31 t b d = 0)
    (choose : ∀ n, n < b.levels → Candidate P R t (levels31 t d n))
    (use : ∀ n, n < b.levels → ApplyOne P R t (levels31 t d n))
    (fold : ∀ n, n < b.levels → let z := output t (levels31 t d n); NoPayment P z z.paid)
    (star : ∀ n, n < b.levels → let z := output t (levels31 t d n); NoPayment P z z.dying) :
    ¬ Subsumes P (root31 d.root) := by
  intro root
  have ended : end31 (levels31 t d b.levels) b.slots = 0 := (Nat.or_eq_zero_iff.mp ok).1
  have last : (levels31 t d b.levels).frontier.active = 0 ∧
      (levels31 t d b.levels).frontier.bad = 0 :=
    Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp ended).1
  have inv : ∀ n, n ≤ b.levels → (levels31 t d n).frontier.bad = 0 →
      Subsumes P (levels31 t d n).frontier := by
    intro n
    induction n with
    | zero => exact fun _ _ => root
    | succ n ih =>
      intro small checked
      obtain ⟨old,bok,cl⟩ := layerOK (s:=levels31 t d n) (t:=t) checked
      have parent := ih (Nat.le_of_succ_le small) old
      have one := branchCover bok (cl parent.1) (choose n small) (use n small)
      exact (propagate checked one (fold n small) (star n small)).2 parent
  obtain ⟨_,i,live,_⟩ := inv _ (Nat.le_refl _) last.2
  have impossible := live 0 (by decide)
  rw [last.1,Nat.zero_testBit] at impossible
  contradiction

end
end T31.Search
