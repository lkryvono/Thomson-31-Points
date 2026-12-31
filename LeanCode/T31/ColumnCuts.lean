module
public import T31.ColumnSum
public import T31.Key4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def onN (x r : ℕ) := maskbit (x >>> 36) 168 r
def filtered (x : ℕ) (f : ℕ → ℕ) (r : ℕ) := if onN x r then f r else 0
def totalTag : ℕ := 2^120+2^132+2^144
def tagMask : ℕ := (2^48-1)*2^120
def lanePrice (x r : ℕ) := read168 x r >>> 104
def laneKey (x r : ℕ) := atN (read168 x r) 104 0

theorem topPrice (x r : ℕ) : lanePrice x r < 2^64 := by
  have := get_lt 168 x r
  rw [lanePrice,read168,Nat.shiftRight_eq_div_pow]
  omega

theorem take_k {k : ℕ} (a : k≤168) (x n : ℕ) :
    x &&& bits (rep 168 n) k = pack 168 n (fun i => atN (read168 x i) k 0) := by
  rw [word_mask (by decide : 0<168)]
  have l : Fits 168 n (fun _ => 2^k-1) := by
    intro _ _
    have := Nat.pow_le_pow_right (by decide : 0<2) a
    have h : 0<2^k := by positivity
    dsimp;omega
  have h : Tight 168 n (x &&& pack 168 n (fun _ => 2^k-1)) := lt_of_le_of_lt Nat.and_le_right (tight_pack l)
  rw [← pack_get h]
  apply pack_eq
  intro i hi
  rw [get_and,get_pack l _ hi,Nat.and_two_pow_sub_one_eq_mod]
  exact (get0 k (read168 x i)).symm

theorem take_price (x n : ℕ) :
    (x >>> 104) &&& bits (rep 168 n) 64 = pack 168 n (lanePrice x) := by
  rw [take_k (by decide : 64≤168)]
  apply pack_eq
  intro i _
  apply Nat.eq_of_testBit_eq
  intro k
  change (get 64 (get 168 (x >>> 104) i) 0).testBit k = (get 168 x i >>> 104).testBit k
  simp only [get_bit,Nat.testBit_shiftRight,mul_zero,zero_add]
  by_cases t : k<64
  · simp [t,show k<168 by omega,show 104+k<168 by omega,show 104+(168*i+k)=168*i+(104+k) by omega]
  simp [t,show ¬104+k<168 by omega]

theorem on_key {x n r h k : ℕ} (t : Tight 168 n x)
    (key : atN (get 168 x r) 40 0 = selectKey h k) : r<n ∧ onN x r = true := by
  have b : r<n := by
    by_contra! h'
    rw [get_none t r h',fetch] at key
    have := (keySmall h k).1
    simp at key
    omega
  have s : 2^36 ≤ selectKey h k ∧ selectKey h k<2^37 := by
    have := fetch_lt h 12 (k%2)
    have := fetch_lt h 12 (2+k/2%2)
    have := fetch_lt h 12 (4+k/4)
    unfold selectKey
    omega
  have u : (get 40 (get 168 x r) 0).testBit 36 = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by rw [get,key]; exact s.1) (by rw [get,key]; exact s.2)
  simp only [get_bit,mul_zero,zero_add,decide_eq_true (by decide : 36<40),
    decide_eq_true (by decide : 36<168),Bool.true_and] at u
  exact ⟨b,by unfold onN maskbit; rw [Nat.testBit_shiftRight,add_comm 36];exact u⟩

theorem filter_pack {x n : ℕ} {f : ℕ → ℕ} (z : Fits 168 n f) :
    bits (rep 168 n &&& (x >>> 36)) 168 &&& pack 168 n f =
    pack 168 n (filtered x f) := by
  rw [Nat.and_comm (rep ..),low_bit (by decide : 0<168),Nat.and_comm,bits_pick le_rfl z]
  rfl

theorem fit_filter {x n k : ℕ} {f : ℕ → ℕ} (a : Fits k n f) : Fits k n (filtered x f) := by
  intro i h
  unfold filtered
  split
  · exact a i h
  positivity

theorem take_tag (x n : ℕ) :
    (rep 168 n &&& (x >>> 36))*totalTag = pack 168 n (filtered x (fun _ => totalTag)) := by
  rw [Nat.and_comm,low_bit (by decide : 0<168),flags,pack_mul]
  exact pack_eq fun i _ => by cases t : maskbit (x >>> 36) 168 i <;> simp [filtered,onN,flag,t]

end
end T31.One.Lane
