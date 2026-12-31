module
public import T31.Pack4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 650000
namespace T31.One.Lane
open Finset Cert
noncomputable section

theorem packed_valid {w n h : ℕ} (hw : h<w)
    (f g : ℕ → ℕ) (hf : Fits h n f) (hg : Fits h n g)
    (pass : (pack w n (fun _ => 2^h)) &&&
      (pack w n f + pack w n (fun _ => 2^h) - pack w n g) = pack w n (fun _ => 2^h))
    {i : ℕ} (hi : i<n) : g i ≤ f i := by
  have hp : Fits w n (fun _ => 2^h) := fun _ _ => Nat.pow_lt_pow_right (by decide) hw
  have hk : Fits w n (fun j => f j + 2^h - g j) := by
    intro j hj
    change f j + 2^h - g j < 2^w
    have a := hf _ hj
    have b : 2^(h+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
    rw [pow_succ] at b
    omega
  rw [pack_add,pack_sub (show ∀ j, j<n → g j ≤ f j + 2^h from
    fun j hj => le_trans (hg j hj).le (Nat.le_add_left _ _)),pack_and hp hk] at pass
  have step := congrArg (fun t => get w t i) pass
  have fit : Fits w n (fun j => 2^h &&& (f j + 2^h - g j)) :=
    fun j hj => lt_of_le_of_lt Nat.and_le_left (hp j hj)
  change get w (pack w n _) i = get w (pack w n _) i at step
  rw [get_pack fit i hi,get_pack hp i hi] at step
  have t := congrArg (fun x : ℕ => x.testBit h) step
  simp only [Nat.testBit_and,Nat.testBit_two_pow_self,Bool.true_and] at t
  by_contra! e
  have a : f i + 2^h - g i < 2^h := by have := hg i hi; omega
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt a] at t
  contradiction

theorem mask_eq {w n : ℕ} (hw : 0<w) :
    Nat.div (Nat.pred (Nat.shiftLeft 1 (w*n))) (Nat.pred (Nat.shiftLeft 1 w)) =
    pack w n (fun _ => 1) := by
  rw [← rep_eq hw]
  simp only [rep,Nat.shiftLeft_eq',Nat.shiftLeft_eq,one_mul,pow_mul,Nat.pred_eq_sub_one]
  rfl

theorem ones_rep : ones = rep 96 1149 := by decide +kernel

theorem rawValid {o m p : ℕ} (h : valid o (Nat.shiftLeft o 95) p m = true) :
    (o <<< 95) &&& (p + (o <<< 95) - m * o) = (o <<< 95) := Nat.eq_of_beq_eq_true h

theorem valid96aux {o n : ℕ} (eq : o = rep 96 n) {p : ℕ → ℕ} {m : ℕ} (hp : Fits 95 n p) (hm : m < 2^95)
    (h : valid o (Nat.shiftLeft o 95) (pack 96 n p) m = true)
    (i : ℕ) (hi : i < n) : m ≤ p i := by
  have t := rawValid h
  rw [Nat.shiftLeft_eq,eq,mul_comm m,rep_mul (by decide : 0 < 96),rep_mul (by decide : 0<96)] at t
  exact packed_valid (w:=96) (n:=n) (by decide : 95<96) p (fun _ => m) hp (fun _ _ => hm) t hi
theorem valid96 {p : ℕ → ℕ} {m : ℕ} (hp : Fits 95 1149 p) (hm : m < 2^95)
    (h : valid ones (Nat.shiftLeft ones 95) (pack 96 1149 p) m = true)
    (i : ℕ) (hi : i < 1149) : m ≤ p i := by
  exact valid96aux (o:=ones) (n:=1149) (p:=p) (m:=m) ones_rep hp hm h i hi
end
end T31.One.Lane
