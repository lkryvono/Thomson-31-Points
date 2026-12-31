module
meta import T31Reader
public import T31.Spread

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192
namespace T31.Search
namespace Words

def rep (w : Nat) := ones31 w * 4294967295
def guard (w : Nat) := ones31 w <<< 31
def low (w : Nat) := ones31 w * 2147483647
def nonzero (w x : Nat) :=
  4294967295 * ((guard w &&& ((guard w + x) - ones31 w)) >>> 31)

theorem low_bit {w i j : Nat} (hi : i < w) (hj : j < 32) :
    (low w).testBit (32*i+j) = decide (j < 31) := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    have step : low (w+1) = 2^32 * low w + (2^31-1) := by
      unfold low
      rw [ones_succ]
      omega
    rw [step,Nat.testBit_two_pow_mul_add _ (by decide : 2^31-1 < (2:Nat)^32)]
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,if_pos hj,Nat.testBit_two_pow_sub_one]
    | succ i =>
      rw [if_neg (by omega),show 32*(i+1)+j-32 = 32*i+j by omega]
      exact ih (by omega)

theorem broadcast {w z i : Nat} (hi : i < w) (hit : z.testBit (32*i) = true) :
    Live ((ones31 w &&& z)*4294967295) i := by
  induction w generalizing z i with
  | zero => omega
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
    intro j hj
    change (u*4294967295).testBit _ = true
    rw [h,Nat.testBit_two_pow_mul_add _ (show (u%2^32)*4294967295 < 2^32 by omega)]
    cases i with
    | zero =>
      have l : u % 2^32 = 1 := by
        have h0 : (u % 2^32).testBit 0 = true := by
          rw [Nat.testBit_mod_two_pow]
          unfold u
          rw [Nat.testBit_and,ones_succ]
          have he : (2^32*ones31 w+1).testBit 0 = true := by rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
          rw [he]
          exact hit
        rw [Nat.testBit_zero] at h0
        have := of_decide_eq_true h0
        omega
      rw [Nat.mul_zero,Nat.zero_add,if_pos hj,l,Nat.one_mul]
      change (2^32-1 : Nat).testBit j = true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hj
    | succ i =>
      rw [if_neg (by omega),show 32*(i+1)+j-32 = 32*i+j by omega]
      have next : (z / 2^32).testBit (32*i) = true := by
        rw [Nat.testBit_div_two_pow,← Nat.mul_succ]
        exact hit
      exact ih (by omega) next _ hj

def Safe (w x : Nat) := ∀ i, i < w → x.testBit (32*i+31) = false

theorem smallLimb {x : Nat} (h : x.testBit 31 = false) : x%2^32 < 2^31 := by
  apply Nat.lt_of_not_ge
  intro hi
  have b := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hi (Nat.mod_lt x (Nat.two_pow_pos _))
  rw [Nat.testBit_mod_two_pow,h,Bool.and_false] at b
  contradiction

theorem bumpSum {w x i k : Nat} (hi : i < w) (hk : k < 31)
    (blank : Safe w x) (hit : x.testBit (32*i+k) = true) :
    (low w + x).testBit (32*i+31) = true := by
  induction w generalizing i x with
  | zero => omega
  | succ w ih =>
    have sm : x%2^32 < 2^31 := smallLimb (blank 0 (Nat.zero_lt_succ w))
    have step : low (w+1) + x = 2^32 * (low w + x/2^32) + (2147483647 + x%2^32) := by
      have e : low (w+1) = 2^32 * low w + 2147483647 := by
        unfold low
        rw [ones_succ]
        omega
      rw [e,Nat.mul_add]
      have eq := Nat.mod_add_div x (2^32)
      omega
    have lt : 2147483647 + x%2^32 < 2^32 := by omega
    rw [step,Nat.testBit_two_pow_mul_add _ lt]
    cases i with
    | zero =>
      have nz : x%2^32 ≠ 0 := by
        intro z
        have b : (x%2^32).testBit k = true := by
          rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and]
          simpa using hit
        rw [z,Nat.zero_testBit] at b
        contradiction
      rw [Nat.mul_zero,Nat.zero_add,if_pos (show 31 < 32 by decide)]
      exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) lt
    | succ i =>
      rw [if_neg (by omega),show 32*(i+1)+31-32 = 32*i+31 by omega]
      apply ih (by omega)
      · intro j hj
        rw [Nat.testBit_div_two_pow,show 32*j+31+32 = 32*(j+1)+31 by omega]
        exact blank _ (by omega)
      · rw [Nat.testBit_div_two_pow,show 32*i+k+32 = 32*(i+1)+k by omega]
        exact hit

theorem bump {w x i k : Nat} (hi : i < w) (hk : k < 31)
    (blank : Safe w x) (hit : x.testBit (32*i+k) = true) :
    (guard w + x - ones31 w).testBit (32*i+31) = true := by
  have asAdd : guard w + x - ones31 w = low w + x := by
    unfold guard low
    rw [Nat.shiftLeft_eq]
    omega
  rw [asAdd]
  exact bumpSum hi hk blank hit

theorem pickGeneral (o x n : Nat) :
    (((o <<< n) &&& x) >>> n) = (o &&& (x >>> n)) := by
  rw [Nat.shiftRight_and_distrib]
  have h : o <<< n >>> n = o := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [h]

theorem pick (w x : Nat) :
    ((guard w &&& x) >>> 31) = (ones31 w &&& (x >>> 31)) :=
  pickGeneral (ones31 w) x 31

theorem plus (o z : Nat) : 4294967295 * (o &&& z) = (o &&& z)*4294967295 :=
  Nat.mul_comm _ _

theorem nonzero_hit {w x i k : Nat} (hi : i < w) (hk : k < 31)
    (blank : Safe w x) (hit : x.testBit (32*i+k) = true) :
    Live (nonzero w x) i := by
  let y := guard w + x - ones31 w
  have hit' : (y >>> 31).testBit (32*i) = true := by
    rw [Nat.testBit_shiftRight,Nat.add_comm 31]
    exact bump hi hk blank hit
  have a := broadcast hi hit'
  have e : nonzero w x = (ones31 w &&& (y >>> 31))*4294967295 :=
    (congrArg (fun z : Nat => 4294967295 * z) (pick w y)).trans (plus _ _)
  exact Eq.mpr (congrArg (fun q => Live q i) e) a

end Words
end T31.Search
