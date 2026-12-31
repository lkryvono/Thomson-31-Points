module
meta import T31Reader
public import T31.Limb
public import T31.Widen

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed
open T31.Net

def chunk (h x i : Nat) := (x/2^(h*i)) % 2^h
variable {w i j h x y n : Nat}

theorem cBit (hj : j<h) (x i : Nat) :
    (chunk h x i).testBit j = x.testBit (h*i+j) := by
  rw [chunk,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,Nat.testBit_div_two_pow,
    Nat.add_comm]

theorem cSmall (h x i : Nat) : chunk h x i < 2^h := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem cStep (h x i : Nat) : chunk h x (i+1) = chunk h (x/2^h) i := by
  rw [chunk,chunk,Nat.div_div_eq_div_mul,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(h*i))]

theorem chunkAdd (safe : ∀ a, a≤i → chunk h x a + chunk h y a < 2^h) :
    chunk h (x+y) i = chunk h x i + chunk h y i := by
  induction i generalizing x y with
  | zero =>
    have sm := safe 0 (Nat.zero_le _)
    simp only [chunk,Nat.mul_zero,Nat.pow_zero,Nat.div_one] at *
    rw [Nat.add_mod,Nat.mod_eq_of_lt sm]
  | succ i ih =>
    have sm := safe 0 (Nat.zero_le _)
    simp only [chunk,Nat.mul_zero,Nat.pow_zero,Nat.div_one] at sm
    have e : x+y = 2^h*(x/2^h+y/2^h)+(x%2^h+y%2^h) := by
      rw [Nat.mul_add,Nat.add_add_add_comm,Nat.div_add_mod,Nat.div_add_mod]
    rw [cStep,cStep,cStep,e,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt sm,Nat.add_zero]
    apply ih
    intro a ha
    rw [←cStep,←cStep]
    exact safe _ (by omega)

theorem maskEq (p : legalShift h) (e : 2*h*n = 32*w) :
    ones31 w * stripe h = period h n := by
  have one : (2^h+1)*stripe h = 4294967295 := by
    rcases p with rfl|rfl|rfl|rfl|rfl <;> decide
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ (2^h))
  have b := periodMul h n
  rw [e,oneHigh] at b
  rw [Nat.mul_left_comm,one,Nat.mul_comm]
  exact (Nat.add_right_cancel b).symm

theorem maskAt (p : legalShift h) (e : 2*h*n = 32*w) (hi : i<n) :
    chunk (2*h) (ones31 w * stripe h) i = 2^h-1 := by
  rw [maskEq p e]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_two_pow_sub_one]
  by_cases sm : b<2*h
  · rw [cBit sm,periodBit hi sm]
  · have le := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt sm)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cSmall _ _ _) le),decide_eq_false (by omega)]

def half (w h x : Nat) := x &&& (ones31 w * stripe h)
def countStep (w h x : Nat) := half w h x + half w h (x >>> h)

theorem halfAt (p : legalShift h) (e : 2*h*n = 32*w) (hi : i<n) (x : Nat) :
    chunk (2*h) (half w h x) i = chunk h x (2*i) := by
  have m := maskAt p e hi
  unfold half chunk
  unfold chunk at m
  rw [Nat.and_div_two_pow,Nat.and_mod_two_pow,m,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (show h≤2*h by omega)),
    Nat.mul_left_comm h 2,Nat.mul_assoc]

theorem fromRight (h x i : Nat) :
    chunk h (x >>> h) (2*i) = chunk h x (2*i+1) := by
  unfold chunk
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←Nat.pow_add,Nat.mul_succ,Nat.add_comm h]

theorem stepAt (p : legalShift h) (e : 2*h*n = 32*w) (hi : i<n) (x : Nat) :
    chunk (2*h) (countStep w h x) i = chunk h x (2*i) + chunk h x (2*i+1) := by
  rw [countStep,chunkAdd,halfAt p e hi,halfAt p e hi,fromRight]
  intro a ha
  have ha' := Nat.lt_of_le_of_lt ha hi
  rw [halfAt p e ha',halfAt p e ha']
  have le : 2^h+2^h ≤ 2^(2*h) := by
    rcases p with rfl|rfl|rfl|rfl|rfl <;> decide
  have := cSmall h x (2*a)
  have := cSmall h (x >>> h) (2*a)
  omega

end T31.Search.Packed
