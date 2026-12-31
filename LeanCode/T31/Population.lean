module
meta import T31Reader
public import T31.Chunks

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed

def onesIn (x a k : Nat) := ((List.range' a k).filter (x.testBit ·)).length
def Counted (w x h z : Nat) :=
  ∀ i, h*(i+1) ≤ 32*w → chunk h z i = onesIn x (h*i) h

theorem onesAdd (x a k : Nat) :
    onesIn x a (2*k) = onesIn x a k + onesIn x (a+k) k := by
  rw [onesIn,onesIn,onesIn,Nat.two_mul,←List.range'_append_1,List.filter_append,List.length_append]

theorem started (w x : Nat) : Counted w x 1 x := by
  intro i _
  rw [onesIn,Nat.one_mul,List.range']
  simp only [List.range',List.filter_cons,List.filter_nil]
  change x/2^(1*i)%2 = _
  rw [Nat.one_mul,Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp only [List.length_cons,List.length_nil] <;> simp_all <;> omega

theorem doubleCount {w x k z n : Nat} (p : legalShift k) (e : 2*k*n = 32*w)
    (h : Counted w x k z) : Counted w x (2*k) (countStep w k z) := by
  intro i hi
  have pos : 0<2*k := by rcases p with rfl|rfl|rfl|rfl|rfl <;> decide
  have upper := Nat.le_of_mul_le_mul_left (Nat.le_trans hi (Nat.le_of_eq e.symm)) pos
  have l : k*(2*i)+k+k ≤ 32*w := by
    rw [Nat.mul_succ,Nat.mul_assoc] at hi
    rw [Nat.mul_left_comm k 2]
    omega
  rw [stepAt p e upper,h _ (by rw [Nat.mul_succ]; omega),h _ (by rw [Nat.mul_succ,Nat.mul_succ]; omega),
      onesAdd,Nat.mul_succ k (2*i),Nat.mul_left_comm k 2,←Nat.mul_assoc]

def count (w x : Nat) :=
  countStep w 16 (countStep w 8 (countStep w 4 (countStep w 2 (countStep w 1 x))))

theorem countSpec (w x : Nat) : Counted w x 32 (count w x) := by
  have a := doubleCount (k:=1) (n:=16*w) (by unfold legalShift; decide) (by omega) (started w x)
  have b := doubleCount (k:=2) (n:=8*w) (by unfold legalShift; decide) (by omega) a
  have c := doubleCount (k:=4) (n:=4*w) (by unfold legalShift; decide) (by omega) b
  have d := doubleCount (k:=8) (n:=2*w) (by unfold legalShift; decide) (by omega) c
  exact doubleCount (k:=16) (n:=w) (by unfold legalShift; decide) (by omega) d

theorem popExact {w i : Nat} (hi : i<w) (x : Nat) :
    lane (count w x) i = ((List.range 32).filter (bit x i ·)).length := by
  have e := countSpec w x i (by omega)
  let m := List.map_add_range' (a:=32*i) 0 32 1
  rw [Nat.add_zero,←List.range_eq_range'] at m
  rw [onesIn,←m,List.filter_map,List.length_map] at e
  exact e

theorem countSmall (w x : Nat) : Small w (count w x) := by
  intro i hi
  rw [popExact hi]
  have h := List.length_filter_le (fun j => bit x i j) (List.range 32)
  rw [List.length_range] at h
  omega

end T31.Search.Packed
