module
public import T31.Axis4
public import T31.Send4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def live (w : Wire) (i : ℕ) := ! (w.exc.testBit (168*i) || (get 168 w.t i).testBit 72)
def signal (w : Wire) := flags 168 w.n (live w)
def traffic (w : Wire) := bits (signal w) 168
def fifo (p : TP) (w : Wire) := transport w.sw (ones4 8192) 64 p.values
def fan (p : TP) (w : Wire) (k : ℕ) := atN (fifo p w) (168*w.n) k

theorem signal_def (w : Wire) :
    ones4 w.n - (ones4 w.n &&& (w.exc ||| (w.t >>> 72))) = signal w := by
  rw [one4,Nat.and_comm,low_bit (by decide : 0<168),rep_eq (by decide : 0<168),flags]
  rw [pack_sub (by intro i hi; unfold flag; split <;> omega)]
  apply pack_eq
  intro i hi
  simp only [live,maskbit,Nat.testBit_or,Nat.testBit_shiftRight,get_bit,decide_eq_true (by decide : 72<168),
    Bool.true_and,add_comm 72]
  cases w.exc.testBit (168*i) <;> cases w.t.testBit (168*i+72) <;> rfl

theorem live_bit {w : Wire} {i : ℕ} (h : i<w.n) (a : live w i = true) :
    get 168 (signal w) i = 1 := by
  rw [signal,flags,get_pack (flag_fits (by decide) _ _) _ h,a];rfl

theorem move_active {w : Wire} {i : ℕ} (h : i<w.n) (a : live w i = true)
    (k : ℕ) (u : k ≤ 168) :
    get 168 (bits (signal w) k) i = 2^k-1 := by rw [signal,mask_at u,if_pos ⟨h,a⟩]

theorem act_cost {n x y t m : ℕ} (a : Sized n 64 x) (b : Sized n 56 y)
    (z : t<2^64) (p : high4 (ones4 n) (t*ones4 n) (x+y) &&& m = m)
    {i : ℕ} (h : i<n) (g : get 168 m i = 1) :
    digit x i + digit y i ≤ (t:ℝ) := by
  have sm : Fits 164 n (fun j => get 168 x j + get 168 y j) := by
    intro j hj
    have := a.2 j hj
    have := b.2 j hj
    dsimp only;omega
  have u : Fits 164 n (fun _ => t) := fun j _ =>
    lt_trans z (Nat.pow_lt_pow_right (by decide) (by decide : 64<164))
  have X : high4 (ones4 n) (t*ones4 n) (x+y) = flags 168 n (cmpF (fun _ => t)
      (fun j => get 168 x j + get 168 y j)) := by
    have q := high_exp u sm
    rw [← pack_add,pack_get a.1,pack_get b.1] at q
    rw [one4,Nat.mul_comm,rep_mul (by decide)]
    exact q
  rw [X,flags] at p
  have w := congrArg (fun z => get 168 z i) p
  change get 168 (_ &&& m) i = _ at w
  rw [get_and,g,get_pack (flag_fits (by decide) _ _) _ h] at w
  have r : get 168 x i + get 168 y i ≤ t := by
    by_contra he
    simp [flag,cmpF,he] at w
  unfold digit;exact_mod_cast r

theorem price_at {p : TP} {w : Wire} {i : ℕ} (h : i<w.n) (a : live w i = true)
    (k : ℕ) :
    get 168 (readU w.n (traffic w) (fan p w) k) i = get 168 (fan p w k) i >>> 104 := by
  have t := move_active h a 168 le_rfl
  have short : get 168 (bits (ones4 w.n) 64) i = 2^64-1 := by
    rw [one4,word_mask (by decide),get_pack (show Fits 168 w.n (fun _ => 2^64-1) from
      fun _ _ => show (2:ℕ)^64-1 < 2^168 by decide) i h]
  rw [readU,get_and,get_and,traffic,t,short,Nat.and_comm (2^168-1),
    Nat.and_two_pow_sub_one_of_lt_two_pow (get_lt ..)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,get_bit,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight,get_bit]
  by_cases e : j < 64
  · simp [e,show 104+j<168 by omega,show j<168 by omega,show 104+(168*i+j) = 168*i+(104+j) by omega]
  simp [e,show ¬104+j<168 by omega]

end
end T31.One.Lane
