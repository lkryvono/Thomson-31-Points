module
meta import T31Reader
public import T31.Flags
public import T31.Verify

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed
open Words

def seg (f : Nat → Nat) : Nat → Nat → Nat → Nat
 | 0,a,n => if n=0 then 0 else f a
 | u+1,a,n => if n≤1 then if n=0 then 0 else f a else
    seg f u a (n/2) ||| seg f u (a+n/2) (n-n/2)

def agg (n : Nat) (f : Nat → Nat) := seg f 5 0 n

theorem segBit (f : Nat → Nat) (u a n b : Nat) (h : n ≤ 2^u) :
    (seg f u a n).testBit b = true ↔ ∃ k, a ≤ k ∧ k < a+n ∧ (f k).testBit b = true := by
  induction u generalizing a n with
  | zero =>
    rw [seg]
    by_cases q : n=0
    · simp [q]
      intros; omega
    · rw [if_neg q]
      exact ⟨fun e => ⟨a,by omega,by omega,e⟩,fun ⟨k,h1,h2,e⟩ => (show k=a by omega) ▸ e⟩
  | succ u ih =>
    rw [seg]
    split
    next t =>
      by_cases q : n=0
      · simp [q]
        intros; omega
      · rw [if_neg q]
        exact ⟨fun e => ⟨a,by omega,by omega,e⟩,fun ⟨k,h1,h2,e⟩ => (show k=a by omega) ▸ e⟩
    next t =>
      rw [Nat.pow_succ] at h
      rw [Nat.testBit_or,Bool.or_eq_true,ih _ _ (by omega),ih _ _ (by omega)]
      constructor
      · rintro (⟨k,h1,h2,e⟩|⟨k,h1,h2,e⟩) <;> exact ⟨k,by omega,by omega,e⟩
      · rintro ⟨k,h1,h2,e⟩
        by_cases q : k<a+n/2
        · exact .inl ⟨k,h1,q,e⟩
        · exact .inr ⟨k,by omega,by omega,e⟩

theorem aggBit {n : Nat} (hn : n≤32) (f : Nat → Nat) (i j : Nat) :
    bit (agg n f) i j = true ↔ ∃ k, k<n ∧ bit (f k) i j = true := by
  simpa only [agg,bit,Nat.zero_le,true_and,Nat.zero_add] using segBit f 5 0 n (32*i+j) hn

def cut (x y : Nat) := (x ||| y) ^^^ y
def flip (w x : Nat) := rep w ^^^ x
def mux (m x y : Nat) := y ^^^ ((x ^^^ y) &&& m)
def sp (w x n : Nat) := spray w x n
def sel (w n x : Nat) (f : Nat → Nat) := agg n (fun k => sp w x k &&& f k)

theorem cutBit (x y i j : Nat) :
    bit (cut x y) i j = true ↔ bit x i j = true ∧ bit y i j = false := by
  simp only [bit,cut,Nat.testBit_or,Nat.testBit_xor]
  cases x.testBit (32*i+j) <;> cases y.testBit (32*i+j) <;> decide

theorem andBit (x y i j : Nat) :
    bit (x &&& y) i j = true ↔ bit x i j = true ∧ bit y i j = true := by
  simp only [bit,Nat.testBit_and,Bool.and_eq_true_iff]
theorem orBit (x y i j : Nat) :
    bit (x ||| y) i j = true ↔ bit x i j = true ∨ bit y i j = true := by
  simp only [bit,Nat.testBit_or,Bool.or_eq_true]

theorem flipBit {w i j : Nat} (hi : i<w) (hj : j<32) (x : Nat) :
    bit (flip w x) i j = true ↔ bit x i j = false := by
  unfold bit
  rw [flip,Nat.testBit_xor,show (rep w).testBit (32*i+j) = true from inWidth hi j hj]
  cases x.testBit (32*i+j) <;> decide

theorem muxBit (x y z i j : Nat) :
    bit (mux x y z) i j = if bit x i j then bit y i j else bit z i j := by
  simp only [bit,mux,Nat.testBit_xor,Nat.testBit_and]
  have f : ∀ a b c : Bool, (c ^^ ((b ^^ c) && a)) = (if a then b else c) := by decide
  exact f _ _ _

theorem selBit {w n i j : Nat} (hi : i<w) (hn : n≤32) (hj : j<32) (x : Nat) (f : Nat → Nat) :
    bit (sel w n x f) i j = true ↔ ∃ k, k<n ∧ bit x i k = true ∧ bit (f k) i j = true := by
  simp only [sel,aggBit hn,andBit,sp,sprayed hi hj]

theorem selOne {w n i j k : Nat} (hi : i<w) (hn : n≤32) (hj : j<32) (hk : k<n)
    {x : Nat} (one : ∀ l, l<n → (bit x i l = true ↔ l=k)) (f : Nat → Nat) :
    bit (sel w n x f) i j = bit (f k) i j := by
  rw [Bool.eq_iff_iff,selBit hi hn hj]
  constructor
  · rintro ⟨l,hl,e,b⟩
    rwa [← (one l hl).mp e]
  · exact fun b => ⟨_,hk,(one _ hk).mpr rfl,b⟩

theorem bitZero {x i : Nat} :
    lane x i = 0 ↔ ∀ j, j<32 → bit x i j = false := by
  constructor
  · intro h j hj
    rw [←laneBit _ _ hj,h,Nat.zero_testBit]
  · intro h
    apply laneExt (laneLt _ _) (by decide)
    intro j hj
    rw [laneBit _ _ hj,h j hj,Nat.zero_testBit]

theorem nonzeroIff {x w i j : Nat} (hi : i<w) (hj : j<32) (s : Small w x) :
    bit (nz w x) i j = true ↔ ∃ k, k<32 ∧ bit x i k = true := by
  rw [testNZ hi hj s,decide_eq_true_eq,Ne,bitZero]
  constructor
  · intro h
    exact Classical.byContradiction fun no => h (fun k hk => Bool.eq_false_iff.mpr (fun e => no ⟨k,hk,e⟩))
  · rintro ⟨k,hk,e⟩ h
    exact Bool.false_ne_true ((h k hk).symm.trans e)

end T31.Search.Packed
