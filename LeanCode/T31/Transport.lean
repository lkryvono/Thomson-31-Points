module
meta import T31Reader
public import T31.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

namespace T31.Search

-- Slots range over all natural indices. A complete block must also exclude
-- surviving slots past the stated width. There is no implicit truncation.
def Flat (m : Nat) : Prop :=
  ∀ i j : Nat, j < 32 → m.testBit (32*i+j) = m.testBit (32*i)

theorem oneHigh (w : Nat) :
    2^(32*w) = 4294967295 * ones31 w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have e : ones31 (w+1) = (2^(32*(w+1)) - 1) / 4294967295 := by
      change ((1 <<< ((w+1) <<< 5)) - 1) / 4294967295 = _
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_comm (w+1)]
    rw [e, Nat.mul_succ, Nat.pow_add, ih]
    omega

theorem ones_succ (w : Nat) :
    ones31 (w+1) = 2^32 * ones31 w + 1 := by
  have a := oneHigh (w+1)
  rw [Nat.mul_succ, Nat.pow_add, oneHigh w] at a
  omega

theorem masks_flat (w z : Nat) : Flat ((ones31 w &&& z)*4294967295) := by
  induction w generalizing z with
  | zero =>
    change Flat ((0 &&& z)*4294967295)
    simp [Flat]
  | succ w ih =>
    let u := ones31 (w+1) &&& z
    have hu : u / 2^32 = ones31 w &&& z / 2^32 := by
      unfold u
      rw [Nat.and_div_two_pow, ones_succ]
      congr 1
      omega
    have lu : u % 2^32 < 2 := by
      unfold u
      rw [Nat.and_mod_two_pow, ones_succ]
      have h : (2^32 * ones31 w + 1) % 2^32 = 1 := by omega
      rw [h, Nat.and_comm]
      exact Nat.and_lt_two_pow _ (n := 1) (by decide)
    have h : u * 4294967295 = 2^32 * ((ones31 w &&& z / 2^32)*4294967295) +
        (u % 2^32)*4294967295 := by
      rw [← hu]
      omega
    intro i j hj
    change (u*4294967295).testBit _ = (u*4294967295).testBit _
    have lt : (u % 2^32)*4294967295 < 2^32 := by omega
    rw [h, Nat.testBit_two_pow_mul_add _ lt, Nat.testBit_two_pow_mul_add _ lt]
    cases i with
    | zero =>
      have l : u % 2^32 = 0 ∨ u % 2^32 = 1 := by omega
      rcases l with h0|h1
      · simp [hj,h0]
      · simp only [h1, Nat.one_mul, Nat.mul_zero, Nat.zero_add, if_pos hj, if_pos (show 0 < 32 by decide)]
        change (2^32-1 : Nat).testBit j = (2^32-1 : Nat).testBit 0
        rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
        simp [hj]
    | succ i =>
      rw [if_neg (by omega), if_neg (by omega), show 32*(i+1)+j-32 = 32*i+j by omega,
        show 32*(i+1)-32 = 32*i by omega]
      exact ih _ _ _ hj

def Live (m i : Nat) : Prop := ∀ j : Nat, j < 32 → m.testBit (32*i+j) = true
def Supported (m x : Nat) : Prop := ∀ b, m.testBit b = false → x.testBit b = false

-- Four semantic data types of movement: keep, slide left, slide right and copy.
-- No direction or collision hypothesis is imported from the witness generator.
def moveBit (down : Bool) (x d : Nat) := if down then x >>> d else x <<< d
def selected (m mask : Nat) := m &&& mask
def stay (m mask : Nat) := m ^^^ selected m mask
def dest (down : Bool) (m mask d : Nat) := moveBit down (selected m mask) d
def moved (down : Bool) (m mask d x : Nat) :=
  x ^^^ (x &&& selected m mask) ||| moveBit down (x &&& selected m mask) d

theorem move_support {m mask d x : Nat} {down : Bool} (clean : Supported m x) :
    Supported (stay m mask ||| dest down m mask d) (moved down m mask d x) := by
  intro b hb
  simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hb
  obtain ⟨hl,hr⟩ := hb
  simp only [moved,Nat.testBit_or,Bool.or_eq_false_iff]
  constructor
  · simp only [stay,selected,Nat.testBit_xor,Nat.testBit_and] at hl ⊢
    cases hm : m.testBit b <;> cases ht : mask.testBit b <;>
      simp [hm,ht] at hl ⊢
    all_goals exact clean _ hm
  · simp only [dest,moveBit,selected] at hr ⊢
    cases down <;> simp [Nat.testBit_and] at hr ⊢ <;> grind

def ValidMove (down : Bool) (m mask d : Nat) : Prop :=
  stay m mask &&& dest down m mask d = 0 ∧
  (down = true → selected m mask = (dest down m mask d <<< d))

def sameSlot (x i y k : Nat) : Prop :=
  ∀ j, j < 32 → x.testBit (32*i+j) = y.testBit (32*k+j)

theorem noCollision {a b : Nat} (h : a &&& b = 0) (i : Nat)
    (hi : a.testBit i = true) : b.testBit i = false := by
  have hh := congrArg (fun x : Nat => x.testBit i) h
  simpa only [Nat.testBit_and,hi,Bool.true_and,Nat.zero_testBit] using hh

theorem shiftRead {down : Bool} {a d b : Nat} (h : down = true → d ≤ b) :
    (moveBit down a d).testBit (if down then b-d else b+d) = a.testBit b := by
  cases down
  · simp [moveBit]
  · have ld := h rfl
    simp [moveBit,Nat.add_sub_of_le ld]

-- Trace any one occupied source slot without interpreting the route as a permutation.
-- The target index works simultaneously for every column.
theorem preserveOne {m mask d i : Nat} {down : Bool} (live : Live m i)
    (flat : Flat mask) (valid : ValidMove down m mask (32*d)) :
    ∃ k, Live (stay m mask ||| dest down m mask (32*d)) k ∧
      ∀ x, Supported m x → sameSlot x i (moved down m mask (32*d) x) k := by
  cases sw : mask.testBit (32*i) with
  | false =>
    have here (j : Nat) (hj : j < 32) : (stay m mask).testBit (32*i+j) = true := by
      simp only [stay,selected,Nat.testBit_and,Nat.testBit_xor,live _ hj,flat _ _ hj,sw]
      rfl
    refine ⟨i,fun j hj => ?_,fun x _ j hj => ?_⟩
    · simp [here _ hj]
    · have off := noCollision valid.1 _ (here j hj)
      have clean : (moveBit down (x &&& selected m mask) (32*d)).testBit (32*i+j) = false := by
        simp only [dest,moveBit] at off ⊢
        cases down <;> simp at off ⊢ <;> grind
      rw [moved,Nat.testBit_or,clean]
      simp [selected,flat _ _ hj,sw]
  | true =>
    have take (j : Nat) (hj : j < 32) : (selected m mask).testBit (32*i+j) = true := by
      simp [selected,live _ hj,flat _ _ hj,sw]
    have ge : down = true → d ≤ i := by
      intro hd
      have hh := take 0 (by decide)
      rw [valid.2 hd,Nat.testBit_shiftLeft] at hh
      simp at hh
      omega
    let k := if down then i-d else i+d
    have read (x j : Nat) :
        (moveBit down x (32*d)).testBit (32*k+j) = x.testBit (32*i+j) := by
      have idx : 32*k+j = if down then 32*i+j-32*d else 32*i+j+32*d := by
        unfold k
        cases h : down
        · simp <;> omega
        · have := ge h
          simp <;> omega
      rw [idx]
      exact shiftRead (by intro h; have := ge h; omega)
    have landAt (j : Nat) (hj : j < 32) :
        (dest down m mask (32*d)).testBit (32*k+j) = true :=
      (read _ _).trans (take _ hj)
    refine ⟨k,fun j hj => ?_,fun x clean j hj => ?_⟩
    · simp [landAt _ hj]
    · have gone := noCollision ((Nat.and_comm _ _).trans valid.1) _ (landAt _ hj)
      have old : (x ^^^ (x &&& selected m mask)).testBit (32*k+j) = false := by
        simp only [stay,Nat.testBit_xor,Nat.testBit_and] at gone ⊢
        have h := clean (32*k+j)
        cases m.testBit (32*k+j) <;> grind
      simp [moved,old,read,take _ hj]

end T31.Search
