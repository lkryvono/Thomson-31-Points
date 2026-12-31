module
meta import T31Reader
public import T31.Aggregate

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed
open Words

variable {w i j x y : Nat}

theorem smallBit (h : Small w x) (hi : i<w) : bit x i 31 = false := by
  rw [←laneBit _ _ (by decide)]
  exact Nat.testBit_lt_two_pow (h i hi)
theorem smallFrom (h : ∀ i, i<w → bit x i 31 = false) : Small w x := by
  intro i hi
  have v := h i hi
  rw [←laneBit _ _ (by decide),headBit _ (laneLt _ _)] at v
  exact Nat.lt_of_not_ge (of_decide_eq_false v)

theorem lowOr (a : Small w x) (b : Small w y) : Small w (x ||| y) := by
  apply smallFrom
  intro i hi
  have h := smallBit a hi
  have f := smallBit b hi
  simp only [bit,Nat.testBit_or] at *
  rw [h,f]; rfl

theorem lowXor (a : Small w x) (b : Small w y) : Small w (x ^^^ y) := by
  apply smallFrom
  intro i hi
  have h := smallBit a hi
  have f := smallBit b hi
  simp only [bit,Nat.testBit_xor] at *
  rw [h,f]; rfl

theorem lowAnd (a : Small w x) (y : Nat) : Small w (x &&& y) := by
  intro i hi
  rw [laneAnd]
  rw [Nat.and_comm]
  exact Nat.and_lt_two_pow _ (n:=31) (a i hi)
theorem lowAndR (x : Nat) (a : Small w y) : Small w (x &&& y) := by
  rw [Nat.and_comm]; exact lowAnd a _

theorem lowCut (a : Small w x) (y : Nat) : Small w (cut x y) := by
  apply smallFrom
  intro i hi
  exact Bool.eq_false_iff.mpr (fun bad => Bool.false_ne_true
    ((smallBit a hi).symm.trans ((cutBit ..).mp bad).1))

theorem lowAgg {f : Nat → Nat} {n : Nat} (hn : n≤32)
    (h : ∀ k, k<n → Small w (f k)) : Small w (agg n f) := by
  apply smallFrom
  intro i hi
  apply Bool.eq_false_iff.mpr
  rw [Ne,aggBit hn]
  rintro ⟨k,hk,h1⟩
  exact Bool.false_ne_true ((smallBit (h k hk) hi).symm.trans h1)

theorem lowSel {f : Nat → Nat} {n : Nat} (hn : n≤32)
    (h : ∀ k, k<n → Small w (f k)) (x : Nat) : Small w (sel w n x f) :=
  lowAgg hn (fun k hk => lowAndR _ (h k hk))

theorem rowsLow {s : State31} (h : revs w s 31 = 0) (k : Nat) (hk : k<31) :
    Small w (rows s k) := by
  apply smallFrom
  intro i hi
  rw [← transpose hi (by decide : 31<32) (by omega : k<32) (rows s)]
  change bit (revs w s 31) i k = false
  rw [h]; exact Nat.zero_testBit _

theorem revsLow (w : Nat) (s : State31) (k : Nat) (hk : k<32) :
    Small w (revs w s k) := by
  apply smallFrom
  intro i hi
  rw [revs,transpose hi (by omega) (by decide)]
  exact Nat.zero_testBit _

theorem wordMask {x : Nat} (w : Nat) : FitsWord w (x &&& rep w) := by
  have top : rep w = 2^(32*w)-1 := ones_mask _
  rw [top,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem noOverflow {x : Nat} (hw : FitsWord w x) (h : Small w x)
    {i j : Nat} (hj : j<32) (live : bit x i j = true) : i<w ∧ j<31 := by
  have hi : i<w := by
    apply Nat.lt_of_not_ge
    intro bad
    exact Bool.false_ne_true ((noHigh hw (show 32*w≤32*i+j by omega)).symm.trans live)
  have := smallBit h hi
  by_cases z : j=31
  · subst j; exact False.elim (Bool.false_ne_true (this.symm.trans live))
  · exact ⟨hi,by omega⟩

end T31.Search.Packed
