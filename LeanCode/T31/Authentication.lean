module
meta import T31Reader
public import T31.Route

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace T31.Net

def tags (n x : Nat) := units n &&& (x >>> 63)
def unmarked (n x : Nat) := units n ^^^ tags n x
def wrong (n x : Nat) :=
  (x ^^^ (x <<< 64)) &&& (unmarked n x * (2^53-1))
def tagged (x i : Nat) := x.testBit (64*i+63) = true
def agrees (x i j : Nat) := ∀ b, b < 53 →
  x.testBit (64*i+b) = x.testBit (64*j+b)

theorem sparseTags (n x : Nat) : Sparse (unmarked n x) := by
  intro i j pos lt
  simp only [unmarked,tags,Nat.testBit_xor,Nat.testBit_and,unitsBit n i j lt]
  simp [Nat.ne_of_gt pos]

theorem tagHere {n i : Nat} (x : Nat) (hi : i < n) :
    (tags n x).testBit (64*i) = x.testBit (64*i+63) := by
  have one : (units n).testBit (64*i) = true := by
    simpa [hi] using unitsBit n i 0 (by decide)
  rw [tags,Nat.testBit_and,one,Bool.true_and,Nat.testBit_shiftRight,Nat.add_comm]

theorem tagHead {n x : Nat} (positive : 0 < n)
    (first : 1 ^^^ (tags n x &&& 1) = 0) : tagged x 0 := by
  have h := congrArg (fun z : Nat => z.testBit (64*0)) first
  simp only [Nat.testBit_xor,Nat.testBit_and,tagHere x positive,Nat.zero_testBit] at h
  change (true ^^ (x.testBit (64*0+63) && true)) = false at h
  unfold tagged
  cases h' : x.testBit (64*0+63) <;> simp_all

theorem predecessor {n x i : Nat} (ok : wrong n x = 0)
    (hi : i+1 < n) (no : ¬tagged x (i+1)) : agrees x (i+1) i := by
  intro b hb
  have one : (units n).testBit (64*(i+1)) = true := by
    simpa [hi] using unitsBit n (i+1) 0 (by decide)
  have miss : (unmarked n x).testBit (64*(i+1)) = true := by
    rw [unmarked,Nat.testBit_xor,tagHere x hi,one]
    unfold tagged at no
    simp [no]
  have h := congrArg (fun z : Nat => z.testBit (64*(i+1)+b)) ok
  have flag := spreadBits (sparseTags n x) (k:=53) (by decide) (i+1) b (by omega)
  simp only [miss,decide_eq_true hb,Bool.true_and] at flag
  simp only [wrong,Nat.testBit_and,flag,Bool.and_true,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.zero_testBit,decide_eq_true (show 64*(i+1)+b ≥ 64 by omega),Bool.true_and,
    show 64*(i+1)+b-64 = 64*i+b by omega] at h
  cases h1 : x.testBit (64*(i+1)+b) <;> cases h2 : x.testBit (64*i+b) <;> simp_all

theorem certified {n x : Nat} (first : tagged x 0) (ok : wrong n x = 0)
    (i : Nat) (hi : i < n) : ∃ j, j < n ∧ tagged x j ∧ agrees x i j := by
  induction i with
  | zero => exact ⟨0,hi,first,fun _ _ => rfl⟩
  | succ i ih =>
    by_cases h : tagged x (i+1)
    · exact ⟨i+1,hi,h,fun _ _ => rfl⟩
    obtain ⟨j,hj,t,a⟩ := ih (by omega)
    exact ⟨j,hj,t,fun b hb => (predecessor ok hi h b hb).trans (a b hb)⟩

theorem networkAuthenticated (k z x : Nat)
    (first : 1 ^^^ (tags (2^k) (swapNet31 k (units (2^k)) z x) &&& 1) = 0)
    (ok : wrong (2^k) (swapNet31 k (units (2^k)) z x) = 0)
    (i : Nat) (hi : i < 2^k) : ∃ j, j < 2^k ∧ tagged x j ∧ agrees x i j := by
  obtain ⟨forward,rev⟩ := netCovers k z x
  obtain ⟨p,hp,atP⟩ := forward i hi
  obtain ⟨q,hq,tag,matchPQ⟩ := certified (tagHead (Nat.two_pow_pos k) first) ok p hp
  obtain ⟨j,hj,atJ⟩ := rev q hq
  refine ⟨j,hj,(atJ 63 (by decide)).symm.trans tag,fun b hb => ?_⟩
  exact (atP b (by omega)).trans ((matchPQ b hb).trans (atJ b (by omega)))

noncomputable def initial (b : Size31) (d : Data31) (key : Nat) : Nat :=
  let k := b.logNet
  let n := Nat.shiftLeft 1 k
  let a := mask31 (Nat.shiftLeft 64 k)
  let fee := Nat.land (Nat.shiftRight d.bill (Nat.mul b.terms 96)) (mask31 (Nat.mul b.terms 32))
  let req := Nat.lor (widen31 k a key) (Nat.shiftLeft (widen31 k a fee) 29)
  let offset := Nat.shiftLeft (Nat.sub n b.entries) 6
  Nat.lor req (Nat.shiftLeft d.price offset)

theorem onesEq (k : Nat) :
    Nat.div (mask31 (Nat.shiftLeft 64 k)) 18446744073709551615 = units (2^k) := by
  have eq : mask31 (Nat.shiftLeft 64 k) = 2^(64*2^k)-1 := by
    change (1 <<< (64 <<< k))-1 = _
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul]
  rw [eq]
  rfl

def verified (o z : Nat) :=
  let mark := o &&& (z >>> 63)
  (1 ^^^ (mark &&& 1) = 0) ∧ (z ^^^ (z <<< 64)) &&& ((o ^^^ mark)*9007199254740991) = 0

theorem lookupAuthenticated (b : Size31) (d : Data31) (key : Nat)
    (ok : lookup31 b d key = 0) (i : Nat) (hi : i < 2^b.logNet) :
    ∃ j, j < 2^b.logNet ∧ tagged (initial b d key) j ∧ agrees (initial b d key) i j := by
  let o := Nat.div (mask31 (Nat.shiftLeft 64 b.logNet)) 18446744073709551615
  have h : verified o (swapNet31 b.logNet o d.switches (initial b d key)) :=
    Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp ok).2
  rw [show o = units (2^b.logNet) from onesEq _] at h
  exact networkAuthenticated b.logNet d.switches (initial b d key) h.1 h.2 i hi

end T31.Net
