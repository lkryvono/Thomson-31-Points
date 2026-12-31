module
meta import T31Reader
public import T31.Stripe

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace T31.Net

-- The two directions are needed separately. Every request reaches an
-- output and every tagged output originated at a genuine table slot.
def Covers (n x y : Nat) :=
  ∀ i, i < n → ∃ j, j < n ∧ ∀ b, b < 64 →
    x.testBit (64*i+b) = y.testBit (64*j+b)

theorem Covers.id (n x : Nat) : Covers n x x :=
  fun i h => ⟨i,h,fun _ _ => rfl⟩

theorem Covers.trans {n x y z : Nat} (p : Covers n x y) (q : Covers n y z) : Covers n x z := by
  intro i hi
  obtain ⟨j,hj,h⟩ := p i hi
  obtain ⟨k,hk,h'⟩ := q j hj
  exact ⟨k,hk,fun b hb => (h b hb).trans (h' b hb)⟩

def On (m i : Nat) := m.testBit (64*i) = true
structure Pairs (n d m : Nat) : Prop where
  sparse : Sparse m
  apart : ∀ i, On m i → i+d < n ∧ ¬ On m (i+d)

theorem switches {k l : Nat} (hl : l < k) (s : Nat) :
    Pairs (2^k) (2^l) ((units (2^k) / Nat.succ (2^(64*2^l))) &&& s) := by
  rw [stripeDiv hl]
  refine ⟨sparseMask (stripeSparse _ _) _,fun i hit => ?_⟩
  rw [On,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨lt,miss⟩ := stripePair hit.1
  rw [← Nat.pow_succ',← Nat.pow_add,show l+1+(k-(l+1)) = k by omega] at lt
  exact ⟨lt,by simp [On,miss]⟩

def diff (x m d : Nat) :=
  (m * (2^64-1)) &&& (x ^^^ (x >>> (64*d)))
def stage (x m d : Nat) :=
  x ^^^ (diff x m d ||| (diff x m d <<< (64*d)))

theorem diffBit {x m d i j : Nat} (s : Sparse m) (hj : j < 64) :
    (diff x m d).testBit (64*i+j) =
      (m.testBit (64*i) && (x.testBit (64*i+j) ^^ x.testBit (64*(i+d)+j))) := by
  rw [diff,Nat.testBit_and,spreadBits s (Nat.le_refl _) _ _ hj,decide_eq_true hj,
    Bool.and_true,Nat.testBit_xor,Nat.testBit_shiftRight,show 64*d+(64*i+j) = 64*(i+d)+j by omega]

theorem leftOff {x m d i j : Nat} (s : Sparse m) (hj : j < 64)
    (left : d ≤ i → ¬ On m (i-d)) :
    (diff x m d <<< (64*d)).testBit (64*i+j) = false := by
  rw [Nat.testBit_shiftLeft]
  by_cases q : d ≤ i
  · have off := left q
    rw [show 64*i+j-64*d=64*(i-d)+j by omega,diffBit s hj]
    unfold On at off
    simp [off]
  · rw [decide_eq_false (by omega),Bool.false_and]

theorem exchanged {n m d i : Nat} (p : Pairs n d m) (take : On m i)
    (x j : Nat) (hj : j < 64) :
    (stage x m d).testBit (64*i+j) = x.testBit (64*(i+d)+j) ∧
    (stage x m d).testBit (64*(i+d)+j) = x.testBit (64*i+j) := by
  have left : d ≤ i → ¬ On m (i-d) := by
    intro hi before
    have no := (p.apart _ before).2
    rw [Nat.sub_add_cancel hi] at no
    contradiction
  have miss := (p.apart _ take).2
  have moved : (diff x m d <<< (64*d)).testBit (64*(i+d)+j) =
      (diff x m d).testBit (64*i+j) := by
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      show 64*(i+d)+j-64*d=64*i+j by omega]
  unfold On at take miss
  rw [stage,Nat.testBit_xor,Nat.testBit_or,leftOff p.sparse hj left,Nat.testBit_xor,
    Nat.testBit_or,moved,diffBit p.sparse hj,diffBit p.sparse hj]
  cases x.testBit (64*i+j) <;> cases x.testBit (64*(i+d)+j) <;> simp [take,miss]

theorem fixed {n m d i : Nat} (p : Pairs n d m)
    (off : ¬ On m i) (left : d ≤ i → ¬ On m (i-d)) (x j : Nat) (hj : j < 64) :
    (stage x m d).testBit (64*i+j) = x.testBit (64*i+j) := by
  unfold On at off
  rw [stage,Nat.testBit_xor,Nat.testBit_or,leftOff p.sparse hj left,diffBit p.sparse hj]
  simp [off]

theorem stageCovers {n m d : Nat} (p : Pairs n d m) (x : Nat) :
    Covers n x (stage x m d) ∧ Covers n (stage x m d) x := by
  have pair (i : Nat) (hi : i < n) :
      ∃ k, k < n ∧ ∀ j, j < 64 →
        (stage x m d).testBit (64*i+j) = x.testBit (64*k+j) ∧
        (stage x m d).testBit (64*k+j) = x.testBit (64*i+j) := by
    by_cases take : On m i
    · exact ⟨i+d,(p.apart i take).1,exchanged p take x⟩
    by_cases second : d ≤ i ∧ On m (i-d)
    · refine ⟨i-d,by omega,fun j hj => ?_⟩
      have h := exchanged p second.2 x j hj
      rw [Nat.sub_add_cancel second.1] at h
      exact h.symm
    · have h : d ≤ i → ¬On m (i-d) := fun le hit => second ⟨le,hit⟩
      exact ⟨i,hi,fun j hj => ⟨fixed p take h x j hj,fixed p take h x j hj⟩⟩
  constructor
  · intro i hi
    obtain ⟨k,hk,h⟩ := pair i hi
    exact ⟨k,hk,fun j hj => (h j hj).2.symm⟩
  · intro i hi
    obtain ⟨k,hk,h⟩ := pair i hi
    exact ⟨k,hk,fun j hj => (h j hj).1⟩

-- Factor the actual recursive network into stages indexed from zero.
noncomputable def exchange31 (k o z j r : Nat) : Nat :=
  let i := Nat.min j (Nat.sub (Nat.add k k) (Nat.add j 2))
  let d := Nat.shiftLeft 64 i
  let m := Nat.div o (Nat.succ (Nat.shiftLeft 1 d))
  let shift := Bool.rec i (Nat.add i d) (Nat.ble k j)
  let sw := Nat.mul (Nat.land m (Nat.shiftRight z shift)) 18446744073709551615
  let diff := Nat.land sw (Nat.xor r (Nat.shiftRight r d))
  Nat.xor r (Nat.lor diff (Nat.shiftLeft diff d))

theorem exchangeCovers (k z j x : Nat) (valid : j < k+k-1) :
    Covers (2^k) x (exchange31 k (units (2^k)) z j x) ∧
    Covers (2^k) (exchange31 k (units (2^k)) z j x) x := by
  let l := Nat.min j (k+k-(j+2))
  let sh := @Bool.rec (fun _ => Nat) l (Nat.add l (Nat.shiftLeft 64 l)) (Nat.ble k j)
  have hl : l < k := by change min j (k+k-(j+2)) < k; omega
  have e : exchange31 k (units (2^k)) z j x =
      stage x ((units (2^k) / Nat.succ (2^(64*2^l))) &&& (z >>> sh)) (2^l) := by
    have dist : 64*2^l = Nat.shiftLeft 64 l := (Nat.shiftLeft_eq 64 l).symm
    have power : 2^(64*2^l) = Nat.shiftLeft 1 (Nat.shiftLeft 64 l) := by
      conv => rhs; rw [show Nat.shiftLeft 1 (Nat.shiftLeft 64 l) = 1*2^(Nat.shiftLeft 64 l)
        from Nat.shiftLeft_eq _ _, Nat.one_mul,← dist]
    rw [power,stage,diff,dist]
    rfl
  rw [e]
  exact stageCovers (switches hl _) x

theorem netCovers (k z x : Nat) :
    Covers (2^k) x (swapNet31 k (units (2^k)) z x) ∧
    Covers (2^k) (swapNet31 k (units (2^k)) z x) x := by
  let loop (n : Nat) := Nat.rec (motive := fun _ => Nat) x (exchange31 k (units (2^k)) z) n
  have all (n : Nat) (hn : n ≤ k+k-1) :
      Covers (2^k) x (loop n) ∧ Covers (2^k) (loop n) x := by
    induction n with
    | zero => exact ⟨Covers.id _ _,Covers.id _ _⟩
    | succ n ih =>
      obtain ⟨a,b⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨c,d⟩ := exchangeCovers k z n (loop n) hn
      exact ⟨a.trans c,d.trans b⟩
  exact all _ (Nat.le_refl (k+k-1))

end T31.Net
