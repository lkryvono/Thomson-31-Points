module
public import T31.R6.Vector

@[expose] public section
namespace T31.Rims.Vec
open CAP
set_option maxHeartbeats 1300000
variable {x y s t j : ℕ}

theorem cmp (a : Fits x s) (b : Fits y t) (p : s<H) (q : t<H) :
    Fits (bits x y) (B-1) ∧ ∀ j, j<n →
      atL (bits x y) j = if atL y j ≤ atL x j then B-1 else 0 := by
  let f := fun j => if atL y j ≤ atL x j then 1 else 0
  have h : high x y = H*rep f :=
    (high_ok a b p q).trans (packSum_mul W n H f)
  have e : high x y >>> 95 = rep f := by
    rw [Nat.shiftRight_eq_div_pow,h,← hs,Nat.mul_div_cancel_left _ (by decide : 0 < H)]
  apply fits _ (fun j _ => by split <;> omega) (by decide)
  change (B-1)*(high x y >>> 95) = _
  rw [e]
  apply Eq.trans (packSum_mul W n (B-1) f).symm
  apply packSum_congr
  intro i _
  unfold f
  split <;> simp

theorem land (a : Fits x s) (b : Fits y t) : x &&& y = rep (fun i => atL x i &&& atL y i) := by
  have e := packSum_and W n (atL x) (atL y) (fun _ _ => slot_lt _ _ _) (fun _ _ => slot_lt _ _ _)
  rw [show packSum W n (atL x) = x from a.as_rep,show packSum W n (atL y) = y from b.as_rep] at e
  exact e

theorem all_mask (x i : ℕ) : atL x i &&& (B-1) = atL x i := by
  rw [atL,bs,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (slot_lt _ _ _)]

theorem max_ok (a : Fits x t) (b : Fits y t) (p : t<H) :
    Fits (larger x y) t ∧ ∀ j, j<n → atL (larger x y) j = max (atL x j) (atL y j) := by
  have mask := cmp a b p p
  have f := spray_ok (x:=B-1) (by decide)
  have g := f.1.sub mask.1 (fun j hj => by rw [f.2 _ hj];exact mask.1.2 _ hj) (by decide)
  have l := land a mask.1
  have r := land b g.1
  apply fits _ (fun j hj => max_le (a.2 j hj) (b.2 j hj)) (p.trans (by decide))
  change (x &&& bits x y) + (y &&& (spray (B-1)-bits x y)) = _
  rw [l,r,rep,rep,← packSum_add]
  apply packSum_congr
  intro i hi
  rw [g.2 _ hi,f.2 _ hi,mask.2 _ hi]
  split
  · rename_i h;rw [all_mask,max_eq_left h];simp
  · rename_i h;rw [max_eq_right (le_of_not_ge h),Nat.sub_zero,all_mask];simp

def below (x m : ℕ) := Nat.beq (high (spray m) x) (spray H)
theorem below_ok (a : Fits x s) (p : s<H) (q : t<H) (h : below x t = true)
    (hj : j<n) : atL x j ≤ t := by
  have r := spray_ok (q.trans (show H<B by decide))
  have eq : high (spray t) x = spray H := Nat.eq_of_beq_eq_true h
  rw [high_ok r.1 a q p] at eq
  have slot := congrArg (fun y => atL y j) eq
  have h0 := (spray_ok (x:=H) (by decide)).2 j hj
  have lim (i : ℕ) (_ : i<n) :
      H*(if atL x i ≤ atL (spray t) i then 1 else 0) < 2^W := by split <;> decide
  change CAP.slot W _ j = _ at slot
  unfold rep at slot
  rw [slot_packSum _ _ _ lim _ hj,h0,r.2 _ hj] at slot
  split at slot
  · assumption
  · norm_num [H] at slot
end T31.Rims.Vec
