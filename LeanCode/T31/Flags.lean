module
meta import T31Reader
public import T31.Limb

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed
open Words

theorem laneTimes {x y i : Nat} (safe : ∀ j, j≤i → lane x j*y < 4294967296) :
    lane (x*y) i = lane x i*y := by
  induction i generalizing x with
  | zero =>
    have sm := safe 0 (Nat.zero_le _)
    simp only [firstLane] at *
    exact (Nat.mod_mul_mod x y 4294967296).symm.trans (Nat.mod_eq_of_lt sm)
  | succ i ih =>
    have sm := safe 0 (Nat.zero_le _)
    rw [firstLane] at sm
    have e : x*y = 4294967296*(x/4294967296*y) + x%4294967296*y := by
      rw [←Nat.mul_assoc,←Nat.add_mul,Nat.div_add_mod]
    rw [laneSuc,laneSuc,e,Nat.mul_add_div (by decide),Nat.div_eq_of_lt sm,Nat.add_zero]
    apply ih
    intro j hj
    rw [←laneSuc]
    exact safe _ (by omega)

theorem oneDigit (n : Nat) : (n &&& 1) = (n.testBit 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and,Nat.testBit_bool_toNat,Bool.and_comm]
  change ((2^0 : Nat).testBit b && n.testBit b) = _
  rw [Nat.testBit_two_pow]
  by_cases q : b=0
  · subst b; rfl
  · simp [q,Ne.symm q]

def spray (w x n : Nat) := ((x >>> n) &&& ones31 w)*4294967295

theorem sprayed {w i j : Nat} (hi : i<w) (hj : j<32) (x n : Nat) :
    bit (spray w x n) i j = bit x i n := by
  have sm (a : Nat) (ha : a ≤ i) :
      lane ((x >>> n) &&& ones31 w) a * 4294967295 < 4294967296 := by
    rw [laneAnd,laneOne (Nat.lt_of_le_of_lt ha hi),oneDigit]
    cases (lane (x >>> n) a).testBit 0 <;> decide
  rw [←laneBit _ _ hj,spray,laneTimes sm,laneAnd,laneOne hi,oneDigit,laneBit _ _ (by decide)]
  unfold bit
  rw [Nat.testBit_shiftRight,Nat.add_zero,Nat.add_comm n]
  cases x.testBit (32*i+n) with
  | false => simp
  | true =>
    change (2^32-1 : Nat).testBit j = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]

theorem topGen {w i : Nat} (hi : i<w) (n : Nat) (hn : 2^n<4294967296) :
    lane (ones31 w <<< n) i = 2^n := by
  rw [Nat.shiftLeft_eq]
  exact laneRepeat hi hn

theorem topLane {w i : Nat} (hi : i<w) : lane (Words.guard w) i = 2147483648 :=
  topGen hi 31 (by decide)

theorem headBit (x : Nat) (h : x<2^32) : x.testBit 31 = decide (2147483648 ≤ x) := by
  by_cases q : 2147483648 ≤ x
  · rw [decide_eq_true q]
    exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt q h
  · rw [decide_eq_false q]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_not_ge q)

theorem guardOr {x : Nat} (hx : x<2147483648) :
    (2147483648 ||| x) = 2147483648 + x := by
  apply Nat.eq_of_testBit_eq
  intro j
  change ((2^31 : Nat) ||| x).testBit j = (2^31 * 1+x : Nat).testBit j
  rw [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_mul_add _ (show x<2^31 from hx)]
  by_cases h : j<31
  · rw [if_pos h,decide_eq_false (by omega),Bool.false_or]
  · have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (n:=2) (i:=31) (j:=j) (by decide) (by omega)))
    rw [if_neg h,off,Bool.or_false,Bool.eq_iff_iff,Nat.testBit_one_eq_true_iff_self_eq_zero,decide_eq_true_eq]
    omega

theorem markedLane {x w i : Nat} (hi : i<w) (h : Small w x) :
    lane (Words.guard w ||| x) i = 2147483648 + lane x i := by
  rw [laneOr,topLane hi,guardOr (h i hi)]

def nz (w x : Nat) := (((x+Words.guard w-ones31 w) &&& Words.guard w) >>> 31)*4294967295

theorem testNZ {w i j x : Nat} (hi : i<w) (hj : j<32) (s : Small w x) :
    bit (nz w x) i j = decide (lane x i ≠ 0) := by
  have e : nz w x = spray w (Words.low w+x) 31 := by
    have eq : x+Words.guard w-ones31 w = Words.low w+x := by
      unfold Words.guard Words.low
      rw [Nat.shiftLeft_eq]
      omega
    rw [nz,eq,Nat.and_comm,pick,Nat.and_comm,spray]
  rw [e,sprayed hi hj,←laneBit _ _ (by decide),headBit _ (laneLt _ _),plusMask s hi]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

def over (w x y : Nat) := (ones31 w ^^^ (((Words.guard w ||| y) - x) &&& Words.guard w) >>> 31)*4294967295

theorem overPick (o z n : Nat) :
    (o ^^^ ((z &&& (o <<< n)) >>> n)) = (((o <<< n) ^^^ z) >>> n) &&& o := by
  have t : o <<< n >>> n = o := by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [Nat.and_comm,pickGeneral,Nat.shiftRight_xor_distrib,t,Nat.and_comm,
      Nat.and_xor_distrib_right,Nat.and_self]

theorem testOver {w i j x y : Nat} (hi : i<w) (hj : j<32)
    (hx : FitsWord w x) (sx : Small w x) (sy : Small w y) :
    bit (over w x y) i j = decide (lane y i < lane x i) := by
  let z := (Words.guard w ||| y) - x
  have ge (r : Nat) (hr : r<w) : lane x r ≤ lane (Words.guard w ||| y) r := by
    rw [markedLane hr sy]
    have := sx r hr
    omega
  have val : lane z i = 2147483648 + lane y i - lane x i := by
    unfold z
    rw [laneSub (wordOrder hx ge) (fun u hu => ge u (by omega)),markedLane hi sy]
  have e : over w x y = spray w (Words.guard w ^^^ z) 31 := by
    exact congrArg (fun u : Nat => u*4294967295) (overPick (ones31 w) z 31)
  rw [e,sprayed hi hj,←laneBit _ _ (by decide),laneXor,topLane hi,Nat.testBit_xor,
      headBit _ (laneLt _ _),val]
  have := sx i hi
  by_cases q : lane y i < lane x i
  · rw [decide_eq_true q,decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false q,decide_eq_true (by omega)]; rfl

end T31.Search.Packed
