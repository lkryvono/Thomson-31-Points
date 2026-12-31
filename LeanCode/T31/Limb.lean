module
meta import T31Reader
public import T31.Transpose

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T31.Search.Packed
def lane (x i : Nat) := (x / 2^(32*i)) % 2^32

theorem laneBit (x i : Nat) {j : Nat} (hj : j<32) :
    (lane x i).testBit j = bit x i j := by
  rw [lane,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.testBit_div_two_pow,
    Nat.add_comm]
  rfl

theorem laneLt (x i : Nat) : lane x i < 4294967296 :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem laneExt {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296)
    (h : ∀ j, j<32 → x.testBit j = y.testBit j) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases q : j<32
  · exact h j q
  · have le : 4294967296 ≤ 2^j := Nat.pow_le_pow_right (n:=2) (i:=32) (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

theorem laneRepeat {w i m : Nat} (hi : i<w) (hm : m < 4294967296) :
    lane (ones31 w*m) i = m := by
  apply laneExt (laneLt _ _) hm
  intro j hj
  rw [laneBit _ _ hj,repeatBit hi hj hm]

@[simp] theorem laneZero (i : Nat) : lane 0 i = 0 := by simp [lane]
@[simp] theorem firstLane (x : Nat) : lane x 0 = x%4294967296 := by simp [lane]

theorem laneSuc (x i : Nat) : lane x (i+1) = lane (x/4294967296) i := by
  unfold lane
  rw [Nat.div_div_eq_div_mul,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(32*i))]

theorem laneAnd (x y i : Nat) : lane (x &&& y) i = lane x i &&& lane y i := by
  unfold lane
  rw [Nat.and_div_two_pow,Nat.and_mod_two_pow]
theorem laneOr (x y i : Nat) : lane (x ||| y) i = lane x i ||| lane y i := by
  unfold lane
  rw [Nat.or_div_two_pow,Nat.or_mod_two_pow]
theorem laneXor (x y i : Nat) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  unfold lane
  rw [Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem laneAdd {x y i : Nat} (safe : ∀ j, j≤i → lane x j + lane y j < 4294967296) :
    lane (x+y) i = lane x i + lane y i := by
  induction i generalizing x y with
  | zero =>
    have sm := safe 0 (Nat.le_refl _)
    simp only [firstLane] at *
    omega
  | succ i ih =>
    have sm := safe 0 (Nat.zero_le _)
    rw [firstLane,firstLane] at sm
    rw [laneSuc,laneSuc,laneSuc,show (x+y)/4294967296 = x/4294967296+y/4294967296 by omega]
    apply ih
    intro j hj
    rw [←laneSuc,←laneSuc]
    exact safe _ (by omega)

theorem laneSub {x y i : Nat} (ge : y ≤ x) (safe : ∀ j, j≤i → lane y j ≤ lane x j) :
    lane (x-y) i = lane x i - lane y i := by
  induction i generalizing x y with
  | zero =>
    have sm := safe 0 (Nat.le_refl _)
    simp only [firstLane] at *
    omega
  | succ i ih =>
    have sm := safe 0 (Nat.zero_le _)
    rw [firstLane,firstLane] at sm
    rw [laneSuc,laneSuc,laneSuc,show (x-y)/4294967296 = x/4294967296-y/4294967296 by omega]
    apply ih (by omega)
    intro j hj
    rw [←laneSuc,←laneSuc]
    exact safe _ (by omega)

def FitsWord (w x : Nat) := x < 2^(32*w)
def Bound (w x m : Nat) := ∀ j, j<w → lane x j < m
def Small (w x : Nat) := Bound w x 2147483648

theorem noHigh {w x : Nat} (h : FitsWord w x) {b : Nat} (le : 32*w ≤ b) :
    x.testBit b = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le))

theorem fitsOf {w x : Nat} (h : ∀ b, 32*w ≤ b → x.testBit b = false) : FitsWord w x := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨j,hj,b⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow bad
  exact Bool.false_ne_true ((h j hj).symm.trans b)

theorem wordOrder {w x y : Nat} (small : FitsWord w x)
    (cmp : ∀ j, j<w → lane x j ≤ lane y j) : x ≤ y := by
  induction w generalizing x y with
  | zero => unfold FitsWord at small; simp at small; omega
  | succ w ih =>
    have l := cmp 0 (by omega)
    rw [firstLane,firstLane] at l
    have top : FitsWord w (x/4294967296) := by
      unfold FitsWord at *
      apply (Nat.div_lt_iff_lt_mul (by decide : 4294967296>0)).mpr
      rw [Nat.mul_succ,Nat.pow_add] at small
      exact small
    have u := ih top (y:=y/4294967296) (fun j hj => by rw [←laneSuc,←laneSuc]; exact cmp _ (by omega))
    omega

theorem repeatSmall {m : Nat} (w : Nat) (hm : m<4294967296) : FitsWord w (ones31 w*m) := by
  have max := Nat.mul_le_mul_left (ones31 w) (show m ≤ 4294967295 by omega)
  unfold FitsWord
  have := oneHigh w
  omega

theorem laneOne {i w : Nat} (hi : i<w) : lane (ones31 w) i = 1 := by
  simpa only [Nat.mul_one] using laneRepeat hi (by decide : 1<4294967296)

theorem plusMask {w x i : Nat} (s : Small w x) (hi : i<w) :
    lane (Words.low w + x) i = 2147483647 + lane x i := by
  unfold Words.low
  rw [laneAdd,laneRepeat hi (by decide)]
  intro j hj
  have jw := Nat.lt_of_le_of_lt hj hi
  rw [laneRepeat jw (by decide)]
  have := s j jw
  omega

end T31.Search.Packed
