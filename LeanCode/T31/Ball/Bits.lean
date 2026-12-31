module
public import T31.CAP.Core.PackedLemmas
public import T31.Ball.Bern

@[expose] public section
namespace T31.Ball.Bern
open CAP
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
def Small (e z : ℕ) := z < 2 ^ (w * 60) ∧ ∀ j, j < 60 → slot w z j < 2^(e+1)

theorem spread_eq (e : ℕ) : spread e = (2^w-2^e)*packSum w 60 (fun _ => 1) := by
  change ((1 <<< w)-(1 <<< e))*ones w 60 = _
  rw [ones_eq _ _ (by decide), Nat.one_shiftLeft, Nat.one_shiftLeft]

theorem safe_small {e z : ℕ} (he : e < w) (h : safe e z = true) : Small e z := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have ht := lt_of_shiftRight_eq_zero (w:=w*60) (a:=z) (Nat.eq_of_beq_eq_true a)
  have hb : z &&& spread (e+1) = 0 := Nat.eq_of_beq_eq_true b
  rw [spread_eq] at hb
  refine ⟨ht, slots_lt_of_and_hi w (e+1) 60 (slot w z) he (fun j _ => slot_lt w z j) ?_⟩
  rw [packSum_slot _ _ _ ht]
  exact hb

theorem leaf_pos {e z : ℕ} (he : e < w) (h : leaf e z = true) :
    ∀ j, j < 60 → 2^e ≤ slot w z j := by
  have h : z &&& spread e = ones w 60 <<< e := Nat.eq_of_beq_eq_true h
  rw [spread_eq,ones_eq _ _ (by decide),Nat.shiftLeft_eq,mul_comm _ (2^e)] at h
  let f := slot w z
  have hf : ∀ j, j < 60 → f j < 2^w := fun j _ => slot_lt _ _ _
  have small : packSum w 60 f = z % 2^(w*60) := by
    refine (packSum_congr w 60 (g := slot w (z % 2^(w*60))) (fun j hj => (slot_mod _ _ _ _ hj).symm)).trans ?_
    exact packSum_slot _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
  have sp : (2^w-2^e)*packSum w 60 (fun _ => 1) < 2^(w*60) := by
    rw [← packSum_const]
    exact packSum_lt _ _ _ (fun j _ => Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  have a := congrArg (fun u => u % 2^(w*60)) h
  change (z &&& _) % _ = _ % _ at a
  rw [Nat.and_mod_two_pow,Nat.mod_eq_of_lt sp,← small] at a
  have b : 2^e < 2^w := Nat.pow_lt_pow_right (by decide) he
  have c : 2^e * packSum w 60 (fun _ => 1) < 2^(w*60) := by
    rw [← packSum_const]
    exact packSum_lt _ _ _ (fun j _ => b)
  rw [Nat.mod_eq_of_lt c] at a
  exact fun j hj => (slots_bounds_of_and_hi _ _ _ _ _ he.le b hf a j hj).1

theorem Small.all {e z : ℕ} (h : Small e z) (j : ℕ) : slot w z j < 2^(e+1) := by
  by_cases hj : j < 60
  · exact h.2 _ hj
  have ht : z < 2^(w*j) := h.1.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left w (Nat.le_of_not_gt hj)))
  rw [slot_eq,Nat.div_eq_of_lt ht,Nat.zero_mod]
  exact Nat.two_pow_pos _

theorem step_ok {e z s : ℕ} (h : Small e z) (he : e+1 < w) :
    Small (e+1) (step s z) ∧ ∀ j, j < 60 → slot w (step s z) j = slot w z j + slot w z (s+j) := by
  let f := fun j => slot w z j + slot w z (s+j)
  have f1 : ∀ j, f j < 2^(e+1+1) := by
    intro j
    rw [pow_succ,mul_two]
    exact Nat.add_lt_add (h.all j) (h.all (s+j))
  have f2 : ∀ j, j<60 → f j < 2^w := fun j _ => (f1 j).trans_le (Nat.pow_le_pow_right (by decide) he)
  have a : step s z = packSum w 60 f := by
    change z + (z >>> (w*s)) = _
    have hr : z / 2^(w*s) < 2^(w*60) := lt_of_le_of_lt (Nat.div_le_self _ _) h.1
    unfold f
    rw [Nat.shiftRight_eq_div_pow,packSum_add,packSum_slot _ _ _ h.1]
    apply congrArg (z + ·)
    exact (packSum_slot w 60 _ hr).symm.trans (packSum_congr _ _ fun j _ => slot_div w z s j)
  rw [a]
  refine ⟨⟨packSum_lt _ _ _ f2,fun j hj => ?_⟩,fun j hj => slot_packSum _ _ _ f2 j hj⟩
  rw [slot_packSum _ _ _ f2 j hj]
  exact f1 _

theorem scale_ok {e z n j : ℕ} (h : Small e z) (he : e+n < w) (hj : j < 60) :
    slot w (z <<< n) j = 2^n * slot w z j := by
  have f : ∀ i, i < 60 → 2^n * slot w z i < 2^w := by
    intro i hi
    have a := Nat.mul_lt_mul_of_pos_left (h.2 i hi) (Nat.two_pow_pos n)
    rw [← pow_add] at a
    exact a.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have a := slot_packSum w 60 _ f j hj
  rw [packSum_mul,packSum_slot _ _ _ h.1] at a
  rw [Nat.shiftLeft_eq,mul_comm]; exact a

theorem bit_and (x y j : ℕ) : slot w (x &&& y) j = slot w x j &&& slot w y j := by
  rw [slot_eq,slot_eq,slot_eq,Nat.and_div_two_pow,Nat.and_mod_two_pow]
theorem bit_xor (x y j : ℕ) : slot w (x ^^^ y) j = slot w x j ^^^ slot w y j := by
  rw [slot_eq,slot_eq,slot_eq,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]
theorem pick_slot (h z y j : ℕ) (hj : j < 60) {p : Prop} [Decidable p]
    (hp : slot w h j = if p then mask w else 0) :
    slot w (pick h z y) j = if p then slot w z j else slot w y j := by
  change slot w (mask (w*60) &&& (y ^^^ (h &&& (z ^^^ y)))) j = _
  rw [Nat.and_comm,mask_eq,Nat.and_two_pow_sub_one_eq_mod,slot_mod _ _ _ _ hj,bit_xor,bit_and,hp]
  split
  · rw [Nat.and_comm,mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (slot_lt _ _ _),
      bit_xor,Nat.xor_comm (slot w z j),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rw [Nat.zero_and,Nat.xor_zero]

theorem push_slot (s z j : ℕ) : slot w (z <<< (w*s)) (s+j) = slot w z j := by
  rw [Nat.shiftLeft_eq]
  simpa only [zero_add] using slot_add_mul_hi w s 0 z j (Nat.two_pow_pos _)

end T31.Ball.Bern
