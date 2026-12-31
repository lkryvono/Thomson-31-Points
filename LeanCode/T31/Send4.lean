module
public import T31.Select4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def full : ℕ := 2^168-1
def Selector (m : ℕ) := ∀ j, get 168 m j = 0 ∨ get 168 m j = full

theorem select_mask (x n : ℕ) : Selector (bits (x &&& rep 168 n) 168) := by
  intro i
  rw [low_bit (by decide : 0<168),mask_at (by decide : 168≤168)]
  split
  · exact Or.inr rfl
  exact Or.inl rfl

theorem self_erase (x y : ℕ) : x ^^^ (x ^^^ y) = y := by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
theorem erase_other (x y : ℕ) : x ^^^ (y ^^^ x) = y := by rw [Nat.xor_comm y x,self_erase]

theorem join_pair (x y : ℕ) {j : ℕ} : ((get 168 x j ^^^ get 168 y j) &&& full) =
    get 168 x j ^^^ get 168 y j :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow (get_lt ..) (get_lt ..))

variable {P : ℕ → Prop} {x m : ℕ}

theorem copy_step (s : Selector m) (d : ℕ) (z : P 0) (h : ∀ i, P (get 168 x i)) (j : ℕ) :
    P (get 168 (x ^^^ ((x ^^^ (x <<< (168*d))) &&& m)) j) := by
  rw [get_xor,get_and,get_xor]
  rcases s j with a|a
  · simpa only [a,Nat.and_zero,Nat.xor_zero] using h j
  rw [a,join_pair x (x <<< (168*d)),self_erase,get_sl]
  split
  · apply h
  exact z

def crossed (x m d : ℕ) :=
  let z := (x ^^^ (x >>> (168*d))) &&& m
  x ^^^ z ^^^ ((z &&& (m ^^^ (m &&& (m >>> (168*d))))) <<< (168*d))

theorem cross_step (s : Selector m) (d : ℕ) (h : ∀ i, P (get 168 x i)) (j : ℕ) :
    P (get 168 (crossed x m d) j) := by
  let z := (x ^^^ (x >>> (168*d))) &&& m
  have cmp (i) : get 168 z i = if get 168 m i = 0 then 0 else
        get 168 x i ^^^ get 168 x (i+d) := by
    unfold z
    rw [get_and,get_xor]
    rcases s i with b|b
    · simp [b]
    rw [b,join_pair,get_sr,if_neg (by decide : full ≠ 0)]
  have first : P (get 168 x j ^^^ get 168 z j) := by
    rw [cmp];split
    · rw [Nat.xor_zero];apply h
    rw [self_erase];apply h
  unfold crossed
  dsimp only
  rw [get_xor,get_xor,get_sl]
  split
  · rename_i l
    change P (get 168 x j ^^^ get 168 z j ^^^ get 168 (z &&& _) _)
    rw [get_and 168 z _ (j-d),get_xor 168 m _ (j-d),get_and 168 m _ (j-d),get_sr 168 m (j-d),Nat.sub_add_cancel l]
    rcases s (j-d) with v|v
    · simp only [v,Nat.zero_and,Nat.xor_zero,Nat.and_zero];exact first
    rcases s j with u|u
    · have a : get 168 z j = 0 := by rw [cmp,u,if_pos rfl]
      have u1 : get 168 z (j-d) &&& full = get 168 z (j-d) := Nat.and_two_pow_sub_one_of_lt_two_pow (get_lt ..)
      rw [v,u,a,Nat.xor_zero,Nat.and_zero,Nat.xor_zero,u1,
        cmp,v,if_neg (by decide : full ≠ 0),Nat.sub_add_cancel l,erase_other]
      apply h
    simp only [u,v,Nat.and_self,Nat.xor_self,Nat.and_zero,Nat.xor_zero]
    exact first
  rw [Nat.xor_zero]
  exact first

theorem send_step (masks n i : ℕ) (z : P 0) (h : ∀ j, P (get 168 x j)) (j : ℕ) :
    P (get 168 (send x masks (ones4 n) i) j) := by
  simp only [send,force_id,one4,show ∀ x : ℕ, Nat.shiftLeft 168 x = 168 * 2^x from fun x => Nat.shiftLeft_eq ..]
  have a := select_mask (masks >>> i) n
  cases h0 : (Nat.ble 24 i && Nat.ble i 38 && !(Nat.beq i 24)) with
  | false =>
    rw [Bool.cond_false]
    generalize (bif Nat.ble i 24 then i else Nat.sub i 39) = k
    exact cross_step a (2^(bif Nat.ble k 12 then k else Nat.sub 24 k)) h j
  | true =>
    rw [Bool.cond_true]
    exact copy_step a (2^(i-25)) z h j

theorem transport_sound (masks n i x j : ℕ) :
    get 168 (transport masks (ones4 n) i x) j = 0 ∨
    ∃ k, get 168 (transport masks (ones4 n) i x) j = get 168 x k := by
  induction i generalizing x with
  | zero => exact Or.inr ⟨j,rfl⟩
  | succ i ih =>
    rw [transport,force_id]
    rcases ih (send x masks (ones4 n) (Nat.sub 63 i)) with u|⟨k,u⟩
    · exact Or.inl u
    rw [u]
    exact send_step (P:=fun t => t = 0 ∨ ∃ l, t = get 168 x l) _ _ _ (Or.inl rfl)
      (fun l => Or.inr ⟨l,rfl⟩) k
end
end T31.One.Lane
