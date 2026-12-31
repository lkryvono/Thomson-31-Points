module
meta import T31Reader
public import T31.Payments

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace T31.Search.Packed

def bit (x i j : Nat) := x.testBit (32*i+j)
theorem repeatBit {w i j m : Nat} (hi : i<w) (hj : j<32) (hm : m < 2^32) :
    bit (ones31 w*m) i j = m.testBit j := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    unfold bit
    rw [ones_succ,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hm]
    cases i with
    | zero => rw [Nat.mul_zero,Nat.zero_add,if_pos hj]
    | succ i =>
      rw [if_neg (by omega),show 32*(i+1)+j-32=32*i+j by omega]
      exact ih (by omega)

def stripe (h : Nat) := 4294967295/(2^h+1)
def lo (h j : Nat) := j % (2*h) < h
instance (h j : Nat) : Decidable (lo h j) := by unfold lo; infer_instance

def legalShift (h : Nat) : Prop := h=1 ∨ h=2 ∨ h=4 ∨ h=8 ∨ h=16

theorem stripeBit {h k : Nat} (p : legalShift h) (hk : k<32) :
    (stripe h).testBit k = decide (lo h k) := by
  have t : ∀ a : Fin 5, ∀ b : Fin 32, (stripe (2^a.val)).testBit b.val =
      decide (lo (2^a.val) b.val) := by decide +kernel
  rcases p with rfl|rfl|rfl|rfl|rfl
  · exact t 0 ⟨_,hk⟩
  · exact t 1 ⟨_,hk⟩
  · exact t 2 ⟨_,hk⟩
  · exact t 3 ⟨_,hk⟩
  · exact t 4 ⟨_,hk⟩

theorem shape {h k : Nat} (p : legalShift h) (hk : k<32) :
    (lo h k → k+h < 32 ∧ (h ≤ k → ¬lo h (k-h))) ∧
    (¬lo h k → h ≤ k ∧ lo h (k-h)) := by
  unfold lo
  rcases p with rfl|rfl|rfl|rfl|rfl <;> omega

def patch (w h x y : Nat) := ((x >>> h) ^^^ y) &&& (ones31 w * stripe h)
theorem patchBit {w i h k : Nat} (p : legalShift h) (hi : i<w) (hk : k<32) (x y : Nat) :
    bit (patch w h x y) i k = ((bit x i (k+h) ^^ bit y i k) && decide (lo h k)) := by
  have b : stripe h < 2^32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have f := repeatBit hi hk b
  unfold bit at *
  rw [patch,Nat.testBit_and,f,stripeBit p hk,Nat.testBit_xor,Nat.testBit_shiftRight,
      show h+(32*i+k)=32*i+(k+h) by omega]

theorem lowSide {w i h k : Nat} (p : legalShift h) (hi : i<w) (hk : k<32) (x y : Nat) :
    bit (x ^^^ (patch w h x y <<< h)) i k =
      if lo h k then bit x i k else bit y i (k-h) := by
  change (x ^^^ (patch w h x y <<< h)).testBit (32*i+k) = _
  rw [Nat.testBit_xor,Nat.testBit_shiftLeft]
  by_cases ge : h ≤ k
  · rw [decide_eq_true (by omega),Bool.true_and,show 32*i+k-h = 32*i+(k-h) by omega]
    change (bit x i k ^^ bit (patch w h x y) i (k-h)) = _
    rw [patchBit p hi (by omega),Nat.sub_add_cancel ge]
    by_cases q : lo h k
    · simp [q,(shape p hk).1 q |>.2 ge]
    · rw [if_neg q,decide_eq_true ((shape p hk).2 q).2,Bool.and_true]
      cases bit x i k <;> cases bit y i (k-h) <;> rfl
  · have l : lo h k := Classical.byContradiction fun ng => ge ((shape p hk).2 ng).1
    rw [if_pos l]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
      simp [bit]
    | succ i =>
      have height : h ≤ 16 := by rcases p with rfl|rfl|rfl|rfl|rfl <;> decide
      have off : ¬lo h (32+k-h) := by
        unfold lo
        rcases p with rfl|rfl|rfl|rfl|rfl <;> omega
      have miss := patchBit p (show i<w by omega) (show 32+k-h < 32 by omega) x y
      rw [decide_eq_false off,Bool.and_false] at miss
      unfold bit at miss
      rw [show 32*(i+1)+k-h=32*i+(32+k-h) by omega,miss,Bool.and_false,Bool.xor_false]
      rfl

theorem highSide {w i h k : Nat} (p : legalShift h) (hi : i<w) (hk : k<32) (x y : Nat) :
    bit (y ^^^ patch w h x y) i k =
      if lo h k then bit x i (k+h) else bit y i k := by
  have m := patchBit p hi hk x y
  unfold bit at *
  rw [Nat.testBit_xor,m]
  by_cases l : lo h k
  · rw [if_pos l,decide_eq_true l,Bool.and_true]
    cases y.testBit (32*i+k) <;> cases x.testBit (32*i+(k+h)) <;> rfl
  · simp [l]

def pass (w h : Nat) (q : Nat → Nat) (j : Nat) :=
  if lo h j then q j ^^^ (patch w h (q j) (q (j+h)) <<< h)
  else q j ^^^ patch w h (q (j-h)) (q j)

def trans (w : Nat) (q : Nat → Nat) : Nat → Nat → Nat
 | 0 => q
 | n+1 => pass w (2^n) (trans w q n)

def addr (n j k : Nat) := 2^n*(j/2^n) + k%2^n

theorem bounds {j k n : Nat} (hn : n<5) (hj : j<32) (hk : k<32) :
    let h := 2^n
    legalShift h ∧
    (lo h j → (lo h k → addr n j k = addr (n+1) j k) ∧
      (¬lo h k → addr n (j+h) (k-h) = addr (n+1) j k)) ∧
    (¬lo h j → (lo h k → addr n (j-h) (k+h) = addr (n+1) j k) ∧
      (¬lo h k → addr n j k = addr (n+1) j k)) := by
  have e : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> simp only [lo,addr,legalShift,Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] <;> refine ⟨by decide,?_⟩ <;> omega

theorem transAt {w i j k n : Nat} (hi : i<w) (hn : n≤5) (hj : j<32) (hk : k<32)
    (q : Nat → Nat) : bit (trans w q n j) i k = bit (q (addr n j k)) i (addr n k j) := by
  induction n generalizing j k with
  | zero => simp [trans,addr,Nat.mod_one]
  | succ n ih =>
    obtain ⟨p,l,r⟩ := bounds hn hj hk
    obtain ⟨_,l',r'⟩ := bounds hn hk hj
    have small : n ≤ 5 := by omega
    rw [trans,pass]
    split
    next a =>
      rw [lowSide p hi hk]
      split
      next b => rw [ih small hj hk,(l a).1 b,(l' b).1 a]
      next b => rw [ih small ((shape p hj).1 a).1 (Nat.lt_of_le_of_lt (Nat.sub_le ..) hk),(l a).2 b,(r' b).1 a]
    next a =>
      rw [highSide p hi hk]
      split
      next b => rw [ih small (Nat.lt_of_le_of_lt (Nat.sub_le ..) hj) ((shape p hk).1 b).1,(r a).1 b,(l' b).2 a]
      next b => rw [ih small hj hk,(r a).2 b,(r' b).2 a]

theorem transpose {w i j k : Nat} (hi : i<w) (hj : j<32) (hk : k<32)
    (q : Nat → Nat) : bit (trans w q 5 j) i k = bit (q k) i j := by
  rw [transAt hi (by decide) hj hk]
  unfold addr
  change bit (q (32*(j/32)+k%32)) i (32*(k/32)+j%32) = _
  rw [Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk]
  simp
end T31.Search.Packed
