module
public import T31.Safe4
public import T31.Oct4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def Sized (n k x : ℕ) := Tight 168 n x ∧ Fits k n (get 168 x)
def digit (x i : ℕ) := (get 168 x i : ℝ)
def readU (n active : ℕ) (eq : ℕ → ℕ) (i : ℕ) :=
  active &&& ((eq i) >>> 104) &&& bits (ones4 n) 64

theorem sized_test {n k x : ℕ} (a : k<168) (h : bits (ones4 n) k &&& x = x) :
    Sized n k x := by
  rw [bits_formula,one4,Nat.and_comm] at h
  exact maskFits a h

theorem sized_sub {n k x y : ℕ} (a : k<168) (h : Sized n k (x ||| y)) :
    Sized n k x ∧ Sized n k y := by
  have t : (x ||| y) &&& bits (ones4 n) k = (x ||| y) := by
    rw [one4,word_mask (by decide : 0<168)]
    rw [← pack_get h.1]
    rw [pack_and (fits_to h.2 a.le) (show Fits 168 n (fun _ => 2^k-1) from
      fun _ _ => lt_of_le_of_lt (Nat.sub_le ..) (Nat.pow_lt_pow_right (by decide) a))]
    exact pack_eq fun i hi => Nat.and_two_pow_sub_one_of_lt_two_pow (h.2 i hi)
  have ex (i : ℕ) := congrArg (fun z : ℕ => z.testBit i) t
  constructor <;> apply sized_test a <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have h' := ex i <;> simp only [Nat.testBit_and,Nat.testBit_or] at h' ⊢ <;> revert h' <;>
    cases (bits (ones4 n) k).testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide

theorem sized_part {w : Wire} (h : Sized (7*w.n) 64 w.v) {k : ℕ} (hk : k<7) :
    Sized w.n 64 (ppart w k) := by
  constructor
  · have t := fetch_lt w.v (168*w.n) k
    rw [pow_mul] at t
    exact t
  intro i hi
  change get 168 (atN w.v (168*w.n) k) i < _
  rw [get_sub _ _ _ _ _ hi]
  apply h.2
  have := Nat.mul_le_mul_left w.n hk
  rw [Nat.mul_succ] at this
  rw [Nat.mul_comm 7]
  omega

theorem sized_read (n active : ℕ) (eq : ℕ → ℕ) (i : ℕ) : Sized n 64 (readU n active eq i) := by
  apply sized_test (by decide)
  unfold readU
  rw [Nat.and_comm, Nat.and_assoc,Nat.and_self]

theorem safe_raw {n h x y z : ℕ} (k : Sized n 36 h) (a : Sized n 64 x)
    (b : Sized n 64 y) (c : Sized n 64 z)
    (g : safe4 (ones4 n) h x y z = true) (i : ℕ) (hi : i<n) :
    SupportsQuad (digit h i) (digit x i) (digit y i) (digit z i) := by
  refine packed_safe k.2 a.2 b.2 c.2 ?_ i hi
  rwa [pack_get k.1,pack_get a.1,pack_get b.1,pack_get c.1,← one4]

theorem axis_result {w : Wire} {active : ℕ} {eq : ℕ → ℕ}
    (pass : checkAxis (ones4 w.n) active w eq = true) (i : ℕ) (hi : i<w.n) :
    Oct (digit w.a i) (digit w.b i) (digit w.c i)
      (fun j => digit (readU w.n active eq j) i) (fun j => digit (ppart w j) i) := by
  simp only [checkAxis,Bool.and_eq_true,Nat.beq_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨p,q⟩,s0⟩,s1⟩,s2⟩,s3⟩,s4⟩,s5⟩,s6⟩ := pass
  have pv : Sized (7*w.n) 64 w.v := sized_test (by decide) p
  have pq : Sized w.n 36 ((w.a ||| w.b) ||| w.c) := sized_test (by decide) q
  obtain ⟨h,c⟩ := sized_sub (by decide) pq
  obtain ⟨a,b⟩ := sized_sub (by decide) h
  have X := sized_read w.n active eq
  have Y := fun j hj => sized_part pv (k:=j) hj
  exact ⟨safe_raw a (X 0) (X 1) (Y 0 (by decide)) s0 i hi,
    safe_raw a (X 2) (X 3) (Y 1 (by decide)) s1 i hi,
    safe_raw a (X 4) (X 5) (Y 2 (by decide)) s2 i hi,
    safe_raw a (X 6) (X 7) (Y 3 (by decide)) s3 i hi,
    safe_raw b (Y 0 (by decide)) (Y 1 (by decide)) (Y 4 (by decide)) s4 i hi,
    safe_raw b (Y 2 (by decide)) (Y 3 (by decide)) (Y 5 (by decide)) s5 i hi,
    safe_raw c (Y 4 (by decide)) (Y 5 (by decide)) (Y 6 (by decide)) s6 i hi⟩
end
end T31.One.Lane
