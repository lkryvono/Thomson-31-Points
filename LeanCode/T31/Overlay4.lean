module
public import T31.Interval4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

abbrev Tests := ℕ → Bool
def combine (a b : Tests) (i : ℕ) := a i || b i
def nextR (b : Tests) (f g : Row) (i : ℕ) := if b i then g i else f i

variable {n x y k : ℕ} {a b : Tests} {f g : Row}

structure Apart (n : ℕ) (b a : Tests) : Prop where
  free : ∀ i, i<n → b i = true → a i = false

theorem flag_get {n i : ℕ} (a : Tests) (h : i<n) :
    get 128 (flags 128 n a) i = flag (a i) :=
  get_pack (flag_fits (by decide : 0<128) n a) _ h

theorem empty_slots (p : flags 128 n b &&& flags 128 n a = 0) : Apart n b a := by
  constructor
  intro i hi hb
  have t := congrArg (fun z => get 128 z i) p
  rw [get_and,flag_get _ hi,flag_get _ hi] at t
  cases h : a i
  · rfl
  simp [hb,h,flag,get,fetch] at t

theorem Apart.plus (u : Apart n b a) :
    flags 128 n a + flags 128 n b = flags 128 n (combine a b) := by
  unfold flags
  rw [pack_add]
  apply pack_eq
  intro i hi
  cases t : b i
  · simp [combine,flag,t]
  simp [combine,flag,t,u.free i hi t]

structure Stored (n x t : ℕ) (a : Tests) (f : Row) : Prop where
  bound : Bound n x t f
  idle : ∀ i, i<n → a i = false → f i = 0

theorem Stored.overlay (u : Stored n x k a f) (s : Bound n y k g) (d : Apart n b a)
    (w : k < 2^128) : Stored n (x+(bits (flags 128 n b) 128 &&& y)) k (combine a b) (nextR b f g) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [u.bound.word,s.word,Nat.and_comm,bits_pick le_rfl (s.fit w),pack_add]
    apply pack_eq
    intro i hi
    cases t : b i
    · simp [nextR,t]
    simp [nextR,t,u.idle _ hi (d.free i hi t)]
  · intro i hi
    unfold nextR
    split
    · exact s.cap i hi
    exact u.bound.cap i hi
  intro i hi h
  have ar : a i = false ∧ b i = false := by simpa [combine] using h
  simp [nextR,ar.2,u.idle _ hi ar.1]

def never : Tests := fun _ => false
theorem empty_store (n k : ℕ) : Stored n 0 k never (fun _ => 0) :=
  ⟨⟨by simp [pack],fun _ _ => Nat.zero_le _⟩,fun _ _ _ => rfl⟩
theorem empty_flags (n : ℕ) : 0 = flags 128 n never := by simp [flags,flag,pack,never]

def selects (f : Row) (key : ℕ) (i : ℕ) := decide (Slice f i 0 = key)
theorem select_column {key : ℕ} (u : Columns n f) (h : key < 2^25) :
    selectK (rep 128 n) (f 0) key = flags 128 n (selects f key) := by
  have eq := match_charge (u.key.fit (by decide : 2^24-1 < (2:ℕ)^25)) h
  rw [u.key.word]
  exact eq

end
end T31.One.Lane.Block
