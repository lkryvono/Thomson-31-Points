module
meta import T31Reader
public import T31.Transport

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search
inductive Col where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 | q17 | q18 | q19 | q20 | q21 | q22 | q23 | q24 | q25 | q26 | q27 | q28 | q29 | q30 | h0 | h1 | h2 | h3 | l4 | l5 | l6 | l7 | cap6 | lane

def col (s : State31) : Col → Nat
  | .q0 => s.q0
  | .q1 => s.q1
  | .q2 => s.q2
  | .q3 => s.q3
  | .q4 => s.q4
  | .q5 => s.q5
  | .q6 => s.q6
  | .q7 => s.q7
  | .q8 => s.q8
  | .q9 => s.q9
  | .q10 => s.q10
  | .q11 => s.q11
  | .q12 => s.q12
  | .q13 => s.q13
  | .q14 => s.q14
  | .q15 => s.q15
  | .q16 => s.q16
  | .q17 => s.q17
  | .q18 => s.q18
  | .q19 => s.q19
  | .q20 => s.q20
  | .q21 => s.q21
  | .q22 => s.q22
  | .q23 => s.q23
  | .q24 => s.q24
  | .q25 => s.q25
  | .q26 => s.q26
  | .q27 => s.q27
  | .q28 => s.q28
  | .q29 => s.q29
  | .q30 => s.q30
  | .h0 => s.h0
  | .h1 => s.h1
  | .h2 => s.h2
  | .h3 => s.h3
  | .l4 => s.l4
  | .l5 => s.l5
  | .l6 => s.l6
  | .l7 => s.l7
  | .cap6 => s.cap6
  | .lane => s.lane

def Clean (s : State31) := ∀ c, Supported s.active (col s c)
def Same (s : State31) (i : Nat) (u : State31) (k : Nat) :=
  ∀ c, sameSlot (col s c) i (col u c) k

def Tracks (s u : State31) : Prop :=
  u.bad = 0 → s.bad = 0 ∧ (Clean s → Clean u ∧
    ∀ i, Live s.active i → ∃ k, Live u.active k ∧ Same s i u k)

theorem Tracks.id (s : State31) : Tracks s s :=
  fun ok => ⟨ok,fun cl => ⟨cl,fun i hi => ⟨i,hi,fun _ _ _ => rfl⟩⟩⟩

theorem Tracks.trans {s u v : State31} (h : Tracks s u) (f : Tracks u v) : Tracks s v := by
  intro ok
  obtain ⟨good,hv⟩ := f ok
  obtain ⟨ok',hu⟩ := h good
  refine ⟨ok',fun cl => ?_⟩
  obtain ⟨cu,pu⟩ := hu cl
  obtain ⟨cv,pv⟩ := hv cu
  refine ⟨cv,fun i hi => ?_⟩
  obtain ⟨j,hj,ij⟩ := pu i hi
  obtain ⟨k,hk,jk⟩ := pv j hj
  exact ⟨k,hk,fun c b hb => (ij c b hb).trans (jk c b hb)⟩

theorem xorOK {x y : Nat} (ok : x ^^^ y = 0) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ht := congrArg (fun z : Nat => z.testBit i) ok
  simp only [Nat.testBit_xor,Nat.zero_testBit] at ht
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

noncomputable def slide (down : Bool) (s : State31) (p : Move31) :=
  if down then slideDown31 s p else slideUp31 s p

theorem slide_active (s : State31) (b : Bool) (p : Move31) :
    (slide b s p).active = stay s.active p.mask ||| dest b s.active p.mask p.distance := by
  cases b <;> rfl

theorem slide_col (s : State31) (b : Bool) (p : Move31) (c : Col) :
    col (slide b s p) c = moved b s.active p.mask p.distance (col s c) := by
  unfold moved
  rw [Nat.and_comm (col s c)]
  cases b <;> cases c <;> rfl

theorem slide_valid (s : State31) (b : Bool) (p : Move31) (ok : (slide b s p).bad = 0) :
    s.bad = 0 ∧ ValidMove b s.active p.mask p.distance := by
  cases b
  · change s.bad ||| (stay s.active p.mask &&& dest false s.active p.mask p.distance) = 0 at ok
    rw [Nat.or_eq_zero_iff] at ok
    exact ⟨ok.1,ok.2,by simp⟩
  · change s.bad ||| (stay s.active p.mask &&& dest true s.active p.mask p.distance) |||
        (selected s.active p.mask ^^^ (dest true s.active p.mask p.distance <<< p.distance)) = 0 at ok
    rw [Nat.or_eq_zero_iff,Nat.or_eq_zero_iff] at ok
    exact ⟨ok.1.1, ok.1.2, fun _ => xorOK ok.2⟩

theorem slide_ok (s : State31) (b : Bool) (mask d : Nat) (flat : Flat mask) :
    Tracks s (slide b s ⟨mask,32*d⟩) := by
  intro ok
  obtain ⟨good,v⟩ := slide_valid _ _ _ ok
  refine ⟨good,fun cl => ⟨fun c => ?_,fun i hi => ?_⟩⟩
  · rw [slide_active,slide_col]
    exact move_support (cl c)
  · obtain ⟨k,hk,r⟩ := preserveOne hi flat v
    rw [slide_active]
    refine ⟨k,hk,fun c => ?_⟩
    rw [slide_col]
    exact r _ (cl c)

def copied (m a d x : Nat) := x ||| ((m ^^^ (m ||| a)) &&& (x <<< d))

theorem fill_col (s : State31) (p : Move31) (c : Col) :
    col (spread31 s p) c = copied s.active p.mask p.distance (col s c) := by
  cases c <;> rfl

theorem spread_ok (s : State31) (p : Move31) : Tracks s (spread31 s p) := by
  intro ok
  have same : (spread31 s p).active = copied s.active p.mask p.distance s.active := rfl
  refine ⟨ok,fun cl => ⟨fun c => ?_,fun i hi => ⟨i,?_,fun c => ?_⟩⟩⟩
  · rw [fill_col,same]
    intro b hb
    have old := cl c b
    have shifted := cl c (b-p.distance)
    simp only [copied,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft] at hb ⊢
    grind
  · rw [same]
    intro j hj
    simp [copied,hi j hj]
  · rw [fill_col]
    intro j hj
    simp [copied,hi j hj]

theorem iter_tracks (n : Nat) (s : State31) (f : Nat → State31 → State31)
    (h : ∀ i r, Tracks r (f i r)) :
    Tracks s (Nat.rec (motive := fun _ => State31) s f n) := by
  induction n with
  | zero => exact Tracks.id s
  | succ n ih => exact ih.trans (h n _)

theorem down_ok (s : State31) (w z n : Nat) : Tracks s (down31 s (ones31 w) z n) := by
  apply iter_tracks
  intro i r
  have h := slide_ok r true _ (2^i) (masks_flat w (z >>> i))
  rw [← Nat.shiftLeft_eq] at h
  exact h

theorem up_ok (s : State31) (w z n : Nat) : Tracks s (up31 s (ones31 w) z n) := by
  apply iter_tracks
  intro j r
  have h := slide_ok r false _ (2^(n-j.succ)) (masks_flat w (z >>> (n-j.succ)))
  rw [← Nat.shiftLeft_eq] at h
  exact h

theorem fill_ok (s : State31) (a n : Nat) : Tracks s (fill31 s a n) :=
  iter_tracks _ _ _ (fun _ _ => spread_ok _ _)

end T31.Search
