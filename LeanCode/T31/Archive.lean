module
meta import T31Reader
public import T31.Discharge

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace T31.Search

-- Receipts need Q and the four label masks. Neither consumer can
-- inspect the discarded hole masks or the ceiling used during growth.
def keep : Col → Bool
  | .h0 | .h1 | .h2 | .h3 | .cap6 | .lane => false
  | _ => true

def agreesAt (row : Row) (s : State31) (i : Nat) : Prop :=
  ∀ c, keep c = true → ∀ j : Fin 32, row c j = (col s c).testBit (32*i+j.val)

def marked (fold : Bool) (s : State31) := if fold then s.paid else s.dying

def Fits (w : Nat) (s : State31) :=
  (∀ c, keep c = true → ∀ b, 32*w ≤ b → (col s c).testBit b = false) ∧
  ∀ fold i, Live (marked fold s) i → i < w

def Receipt (fold : Bool) (row : Row) (s : State31) :=
  ∃ i, Live (marked fold s) i ∧ agreesAt row s i

theorem atSource (s : State31) (i : Nat) : agreesAt (payload s i) s i := by
  intro c hc j
  cases c <;> first | rfl | contradiction

theorem agreesAt.move {s u : State31} {i j : Nat} {row : Row}
    (h : agreesAt row s i) (e : Same s i u j) : agreesAt row u j := by
  intro c hc k
  exact (h c hc k).trans (e c k.val k.isLt)

noncomputable section
def combine (x y w : Nat) := (x <<< (w <<< 5)) ||| y
def book (x y : State31) (w : Nat) := append31 x y ⟨Nat.shiftLeft w 5⟩

theorem comboWidth (w : Nat) : w <<< 5 = 32*w :=
  (Nat.shiftLeft_eq w 5).trans (Nat.mul_comm w 32)

theorem comboBelow {i j w : Nat} (hi : i < w) (hj : j < 32) (x y : Nat) :
    (combine x y w).testBit (32*i+j) = y.testBit (32*i+j) := by
  rw [combine,comboWidth,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_false (by omega),
    Bool.false_and,Bool.false_or]

theorem comboAbove {j : Nat} (hj : j < 32) (i w x y : Nat) :
    (combine x y w).testBit (32*(w+i)+j) = (x.testBit (32*i+j) || y.testBit (32*(w+i)+j)) := by
  rw [combine,comboWidth,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),
    Bool.true_and,show 32*(w+i)+j-32*w = 32*i+j by omega]

theorem bookCol (x y : State31) (w : Nat) (c : Col) (hc : keep c = true) :
    col (book x y w) c = combine (col x c) (col y c) w := by
  cases c <;> first | rfl | contradiction

theorem bookMark (fold : Bool) (x y : State31) (w : Nat) :
    marked fold (book x y w) = combine (marked fold x) (marked fold y) w := by
  cases fold <;> rfl

theorem bookNew {fold : Bool} (x : State31) {y : State31} {w i : Nat}
    (fits : Fits w y) (pay : Live (marked fold y) i) :
    Receipt fold (payload y i) (book x y w) := by
  have hi := fits.2 fold i pay
  refine ⟨i,fun j hj => ?_,fun c hc j => ?_⟩
  · rw [bookMark,comboBelow hi hj,pay j hj]
  · rw [bookCol _ _ _ c hc,comboBelow hi j.isLt]
    exact atSource y i c hc j

theorem bookOld {fold : Bool} {x y : State31} {w : Nat} {p : Row}
    (fits : Fits w y) (seen : Receipt fold p x) : Receipt fold p (book x y w) := by
  obtain ⟨i,live,matchQ⟩ := seen
  refine ⟨w+i,fun j hj => ?_,fun c hc j => ?_⟩
  · rw [bookMark,comboAbove hj,live j hj,Bool.true_or]
  · rw [bookCol _ _ _ c hc,comboAbove j.isLt,fits.1 c hc _ (by omega),Bool.or_false]
    exact matchQ c hc j

def FitsAll (t : Tables31) (d : Data31) (n : Nat) :=
  ∀ j, j < n → let s := levels31 t d j;
    Fits (hintsOf s.tape).width (output t s)

theorem recorded {t : Tables31} {d : Data31} {n i j : Nat} {fold : Bool}
    (all : FitsAll t d n) (lt : j < n)
    (live : Live (marked fold (output t (levels31 t d j))) i) :
    Receipt fold (payload (output t (levels31 t d j)) i) (levels31 t d n).archive := by
  induction n with
  | zero => omega
  | succ n ih =>
    let s := levels31 t d n
    change Receipt _ _ (book s.archive (output t s) (hintsOf s.tape).width)
    by_cases q : j = n
    · subst j
      exact bookNew s.archive (all n (Nat.lt_succ_self _)) live
    · exact bookOld (all n (Nat.lt_succ_self _))
        (ih (fun u hu => all u (by omega)) (by omega))

def take (fold : Bool) (s : State31) :=
  if fold then trim31 {s with active := s.paid} else deaths31 s

theorem takeMask (f : Bool) (s : State31) : (take f s).active = marked f s := by
  cases f <;> rfl

theorem takeCol (f : Bool) (s : State31) (c : Col) :
    col (take f s) c = marked f s &&&
      (if f && (match c with | .lane => true | _ => false) then 0 else col s c) := by
  cases f <;> cases c <;> first | rfl | exact (Nat.and_zero s.paid).symm

theorem takeClean (f : Bool) (s : State31) : Clean (take f s) := by
  intro c b hb
  rw [takeMask] at hb
  rw [takeCol,Nat.testBit_and,hb,Bool.false_and]

theorem exported {f : Bool} {s u : State31} {row : Row}
    (r : Receipt f row s) (tr : Tracks (take f s) u) (ok : u.bad = 0) :
    ∃ k, Live u.active k ∧ agreesAt row u k := by
  obtain ⟨i,h,matchQ⟩ := r
  have h' : Live (take f s).active i := by rwa [takeMask]
  obtain ⟨k,live,e⟩ := ((tr ok).2 (takeClean _ _)).2 i h'
  refine ⟨k,live,agreesAt.move ?_ e⟩
  intro c hc j
  rw [takeCol,Nat.testBit_and,h j.val j.isLt,Bool.true_and,matchQ c hc j]
  cases c <;> first | contradiction | simp

end
end T31.Search
