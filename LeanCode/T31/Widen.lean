module
meta import T31Reader
public import T31.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
namespace T31.Net

-- Low half of every 2w-bit group.
def period (w : Nat) : Nat → Nat
 | 0 => 0
 | s+1 => 2^(2*w) * period w s + (2^w-1)

theorem periodMul (w s : Nat) :
    (2^w+1)*period w s + 1 = 2^(2*w*s) := by
  induction s with
  | zero => simp [period]
  | succ s ih =>
    have hp : (2^w+1)*(2^w-1) + 1 = 2^(2*w) := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.two_mul,Nat.pow_add]
      have h := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_right w w)
      rw [Nat.pow_add] at h
      have := Nat.two_pow_pos w
      omega
    rw [period,Nat.mul_add,Nat.add_assoc,hp,Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^(2*w)),
        ← ih,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

theorem periodDiv (w s : Nat) :
    (2^(2*w*s)-1)/(2^w+1) = period w s := by
  rw [← periodMul, Nat.add_sub_cancel,Nat.mul_comm]
  exact Nat.mul_div_cancel _ (Nat.zero_lt_succ _)

theorem periodBit {s i j w : Nat} (hi : i < s) (hj : j < 2*w) :
    (period w s).testBit (2*w*i+j) = decide (j<w) := by
  have sm : 2^w-1 < (2:Nat)^(2*w) := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show w ≤ 2*w by omega)
    have := Nat.two_pow_pos w
    omega
  induction s generalizing i with
  | zero => omega
  | succ s ih =>
    rw [period,Nat.testBit_two_pow_mul_add _ sm]
    cases i with
    | zero => rw [Nat.mul_zero,Nat.zero_add,if_pos hj,Nat.testBit_two_pow_sub_one]
    | succ i =>
      rw [Nat.mul_succ,if_neg (by omega),show 2*w*i+2*w+j-2*w = 2*w*i+j by omega,ih (by omega)]

def Expanded (x z w s : Nat) : Prop :=
  ∀ i, i < s → ∀ j, j < 2*w →
    z.testBit (2*w*i+j) = (decide (j<w) && x.testBit (w*i+j))

theorem startExp {x w : Nat} (bound : x < 2^w) : Expanded x x w 1 := by
  intro i hi j hj
  rw [show i=0 by omega,Nat.mul_zero,Nat.mul_zero,Nat.zero_add]
  by_cases q : j < w
  · simp [q]
  · have h := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (show w ≤ j by omega)))
    simp [q,h]

theorem skipGap {x z w s i j : Nat} (hz : Expanded x z (2*w) s)
    (hi : i < s) (hj : j < w) :
    (z <<< w).testBit (2*w*(2*i)+j) = false := by
  rw [Nat.testBit_shiftLeft]
  cases i with
  | zero => rw [Nat.mul_zero,Nat.zero_add,decide_eq_false (by omega),Bool.false_and]
  | succ i =>
    have g := hz i (by omega) (3*w+j) (by omega)
    rw [decide_eq_false (by omega),Bool.false_and] at g
    rw [Nat.mul_left_comm (2*w) 2,Nat.mul_succ,Nat.mul_add,← Nat.mul_assoc 2 (2*w) i,
      show 2*(2*w)*i+2*(2*w)+j-w = 2*(2*w)*i+(3*w+j) by omega,g,Bool.and_false]

theorem twiceExp {x z w s : Nat} (hz : Expanded x z (2*w) s) :
    Expanded x (period w (2*s) &&& (z ||| (z <<< w))) w (2*s) := by
  intro i hi j hj
  rw [Nat.testBit_and,periodBit hi hj]
  by_cases small : j < w
  · rw [decide_eq_true small,Bool.true_and,Bool.true_and,Nat.testBit_or]
    let r := i/2
    have hr : r < s := by unfold r; omega
    have idx : i = 2*r ∨ i = 2*r+1 := by unfold r; omega
    rcases idx with e|e
    · rw [e,skipGap hz hr small,Bool.or_false,Nat.mul_left_comm (2*w) 2,
        ← Nat.mul_assoc,hz r hr j (by omega),decide_eq_true hj,Bool.true_and,
        Nat.mul_left_comm w 2, ← Nat.mul_assoc]
    · have off := hz r hr (2*w+j) (by omega)
      rw [decide_eq_false (by omega),Bool.false_and] at off
      have on := hz r hr (w+j) (by omega)
      rw [decide_eq_true (by omega),Bool.true_and] at on
      rw [e,Nat.mul_succ,Nat.mul_left_comm (2*w) 2,← Nat.mul_assoc 2 (2*w) r,
          Nat.add_assoc,off,Bool.false_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
          show 2*(2*w)*r+(2*w+j)-w = 2*(2*w)*r+(w+j) by omega,on,
          Nat.mul_succ,Nat.mul_left_comm w 2,← Nat.mul_assoc 2 w r,Nat.add_assoc]
  · rw [decide_eq_false small,Bool.false_and,Bool.false_and]

theorem maskPower (k : Nat) : mask31 (Nat.shiftLeft 64 k) = 2^(64*2^k)-1 := by
  change (1 <<< (64 <<< k))-1 = _
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul]

theorem wideExp (k x : Nat) (bound : x < 2^(32*2^k)) :
    Expanded x (widen31 k (mask31 (Nat.shiftLeft 64 k)) x) 32 (2^k) := by
  let loop (n : Nat) := Nat.rec (motive := fun _ => Nat) x (fun j r =>
    let d := Nat.shiftLeft 32 (Nat.sub k (Nat.succ j))
    let m := Nat.div (mask31 (Nat.shiftLeft 64 k)) (Nat.succ (Nat.shiftLeft 1 d))
    Nat.land m (Nat.lor r (Nat.shiftLeft r d))) n
  have inv (n : Nat) (le : n ≤ k) :
      Expanded x (loop n) (32*2^(k-n)) (2^n) := by
    induction n with
    | zero => exact startExp bound
    | succ n ih =>
      let w := 32*2^(k-(n+1))
      have old : 32*2^(k-n) = 2*w := by
        unfold w
        rw [show k-n = k-(n+1)+1 by omega,Nat.pow_succ',Nat.mul_left_comm 32]
      have prev := ih (by omega)
      rw [old] at prev
      have total : 64*2^k = 2*w*(2*2^n) := by
        unfold w
        rw [← Nat.pow_succ',← Nat.mul_assoc 2 32,Nat.mul_assoc,← Nat.pow_add,
            show k-(n+1)+(n+1) = k by omega]
      have shift : Nat.shiftLeft 32 (Nat.sub k (Nat.succ n)) = w := Nat.shiftLeft_eq _ _
      have mask : Nat.div (mask31 (Nat.shiftLeft 64 k))
          (Nat.succ (Nat.shiftLeft 1 (Nat.shiftLeft 32 (Nat.sub k (Nat.succ n))))) =
          period w (2*2^n) := by
        rw [shift,maskPower,total]
        change (2^(2*w*(2*2^n))-1)/((1 <<< w)+1) = _
        rw [Nat.shiftLeft_eq,Nat.one_mul,periodDiv]
      have ans := twiceExp prev
      rw [← mask] at ans
      change Expanded x (_ &&& (loop n ||| (loop n <<< (Nat.shiftLeft 32 (Nat.sub k (Nat.succ n)))))) w (2^(n+1))
      rw [Nat.pow_succ']
      rw [← shift] at ans ⊢
      exact ans
  have ans := inv k (Nat.le_refl k)
  rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at ans
  exact ans

end T31.Net
