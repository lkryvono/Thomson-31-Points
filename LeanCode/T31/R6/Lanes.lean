module
public import T31.R6.RingSum
public import T31.CAP.Core.PackedLemmas
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace T31.Wide
open CAP
set_option maxHeartbeats 600000
abbrev wd : ℕ := 48
abbrev top : ℕ := 140737488355328
def tag (x j : ℕ) := (slot wd x j).testBit 47 = true
def rep (n a : ℕ) := Nat.mul a (ones wd n)
def check (n x : ℕ) := let m := rep n top; Nat.beq (Nat.land x m) m

variable {n a x y i j s t : ℕ}
def Room (n x a : ℕ) := x < 2 ^ (wd*n) ∧ ∀ i, i < n → slot wd x i ≤ a

theorem Room.add (hx : Room n x s) (hy : Room n y t)
    (sm : s+t < 2^wd) :
    Room n (x+y) (s+t) ∧ ∀ i, i < n → slot wd (x+y) i = slot wd x i + slot wd y i := by
  let f (i : ℕ) := slot wd x i + slot wd y i
  have bound (i) (hi : i<n) : f i ≤ s+t := Nat.add_le_add (hx.2 i hi) (hy.2 i hi)
  have low (i) (hi : i<n) : f i < 2^wd := lt_of_le_of_lt (bound i hi) sm
  have h : x+y = packSum wd n f := by
    unfold f
    rw [packSum_add,packSum_slot _ _ _ hx.1,packSum_slot _ _ _ hy.1]
  rw [h]
  refine ⟨⟨packSum_lt _ _ _ low,fun j hj => ?_⟩,fun i hi => slot_packSum _ _ _ low i hi⟩
  rw [slot_packSum _ _ _ low j hj]
  exact bound _ hj

theorem repeat_ok (n : ℕ) (ha : a < 2^wd) :
    Room n (rep n a) a ∧ ∀ j, j < n → slot wd (rep n a) j = a := by
  have h : rep n a = packSum wd n (fun _ => a) := by
    rw [rep,ones_eq _ _ (by decide),packSum_const _ _ a]; rfl
  rw [h]
  have low := fun (i : ℕ) (_ : i<n) => ha
  have slot := fun j hj => slot_packSum wd n (fun _ => a) low j hj
  exact ⟨⟨packSum_lt _ _ _ low,fun i hi => (slot i hi).le⟩,slot⟩

theorem tag_ge (h : tag x j) : top ≤ slot wd x j := by
  by_contra! hlt
  exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt (i:=47) hlt).symm.trans h)

theorem tag_or : tag (x ||| y) j ↔ tag x j ∨ tag y j := by
  have h : slot wd (x ||| y) j = slot wd x j ||| slot wd y j := by
    rw [slot_eq,slot_eq,slot_eq,Nat.or_div_two_pow,Nat.or_mod_two_pow]
  rw [tag,h,Nat.testBit_or,Bool.or_eq_true]
  rfl

theorem tag_check (ok : check n x = true) (hj : j<n) : tag x j := by
  have eq : x &&& rep n top = rep n top := Nat.eq_of_beq_eq_true ok
  have h := congrArg (fun y => (slot wd y j).testBit 47) eq
  have land (a b : ℕ) : slot wd (a &&& b) j = slot wd a j &&& slot wd b j := by
    rw [slot_eq,slot_eq,slot_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  simp only [land,Nat.testBit_and,(repeat_ok n (a:=top) (by decide)).2 j hj,
    show Nat.testBit top 47 = true by decide,Bool.and_true] at h
  exact h

def join (n x y : ℕ) := Nat.add x (Nat.shiftLeft y (Nat.mul wd n))

theorem join_room {m : ℕ} (a : Room n x s) (b : Room m y s) :
    Room (n+m) (join n x y) s := by
  change Room _ (x + (y <<< (wd*n))) _
  rw [Nat.shiftLeft_eq]
  refine ⟨add_mul_lt_two_pow wd n m x y a.1 b.1,?_⟩
  intro i hi
  by_cases e : i<n
  · rw [slot_add_mul_lo _ _ _ _ _ a.1 e]
    exact a.2 i e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
  rw [slot_add_mul_hi _ _ _ _ _ a.1]
  exact b.2 _ (by omega)

def five (n a b c d e : ℕ) := join n a (join n b (join n c (join n d e)))

theorem five_room {a b c d e : ℕ}
    (ha : Room n a s) (hb : Room n b s) (hc : Room n c s) (hd : Room n d s)
    (he : Room n e s) : Room (5*n) (five n a b c d e) s := by
  rw [show 5*n = n+(n+(n+(n+n))) by omega]
  exact join_room ha (join_room hb (join_room hc (join_room hd he)))

theorem five_slot {a b c d e : ℕ}
    (ha : Room n a s) (hb : Room n b s) (hc : Room n c s) (hd : Room n d s)
    (hj : j<n) (hi : i<5) : slot wd (five n a b c d e) (i*n+j) =
    slot wd (if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e) j := by
  have lo (x y) (hx : Room n x s) : slot wd (join n x y) j = slot wd x j := by
    change slot wd (x + (y <<< (wd*n))) j = _
    rw [Nat.shiftLeft_eq,slot_add_mul_lo _ _ _ _ _ hx.1 hj]
  have high (x y k) (hx : Room n x s) : slot wd (join n x y) (n+k) = slot wd y k := by
    change slot wd (x + (y <<< (wd*n))) (n+k) = _
    rw [Nat.shiftLeft_eq,slot_add_mul_hi _ _ _ _ _ hx.1]
  unfold five
  interval_cases i <;> norm_num
  all_goals first | exact lo _ _ ha | skip
  all_goals try rw [show 2*n+j=n+(n+j) by omega]
  all_goals try rw [show 3*n+j=n+(n+(n+j)) by omega]
  all_goals try rw [show 4*n+j=n+(n+(n+(n+j))) by omega]
  all_goals simp only [high _ _ _ ha,high _ _ _ hb,high _ _ _ hc,high _ _ _ hd,
    lo _ _ hb,lo _ _ hc,lo _ _ hd]

end T31.Wide
