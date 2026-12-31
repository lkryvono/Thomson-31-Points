module
meta import T31Reader
public import T31.Layout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

variable {x y w h : Nat}

theorem fitOr (a : FitsWord w x) (b : FitsWord w y) : FitsWord w (x ||| y) := by
  apply fitsOf
  intro i hi
  rw [Nat.testBit_or,noHigh a hi,noHigh b hi]
  rfl

theorem fitXor (a : FitsWord w x) (b : FitsWord w y) : FitsWord w (x ^^^ y) := by
  apply fitsOf
  intro i hi
  rw [Nat.testBit_xor,noHigh a hi,noHigh b hi]
  rfl

theorem fitCut (a : FitsWord w x) (y : Nat) : FitsWord w (cut x y) := by
  apply fitsOf
  intro i hi
  rw [cut,Nat.testBit_xor,Nat.testBit_or,noHigh a hi,Bool.false_or,Bool.xor_self]

theorem fitAnd (a : FitsWord w x) (y : Nat) : FitsWord w (x &&& y) :=
  Nat.lt_of_le_of_lt Nat.and_le_left a

theorem fitRight (x : Nat) (a : FitsWord w y) : FitsWord w (x &&& y) :=
  Nat.lt_of_le_of_lt Nat.and_le_right a

theorem fitSpray (w x k : Nat) : FitsWord w (sp w x k) := by
  apply Nat.lt_of_le_of_lt _ (repeatSmall w (by decide : 4294967295<4294967296))
  exact Nat.mul_le_mul_right _ Nat.and_le_right

theorem fitZero (w : Nat) : FitsWord w 0 := Nat.two_pow_pos _

theorem fitAggregate {f : Nat → Nat} {n : Nat} (hn : n≤32)
    (q : ∀ j, j<n → FitsWord w (f j)) : FitsWord w (agg n f) := by
  apply fitsOf
  intro i hi
  apply Bool.eq_false_iff.mpr
  rw [Ne,agg,segBit _ _ _ _ _ hn]
  rintro ⟨j,_,hj,hj'⟩
  rw [Nat.zero_add] at hj
  rw [noHigh (q j hj) hi] at hj'
  contradiction

theorem fitSel {n : Nat} (hn : n≤32) (w x : Nat) (f : Nat → Nat) : FitsWord w (sel w n x f) :=
  fitAggregate hn (fun j _ => fitAnd (fitSpray _ _ _) _)

theorem fitPatch (p : legalShift h) (w x y : Nat) : FitsWord w (patch w h x y) := by
  apply fitRight
  apply repeatSmall
  rcases p with rfl|rfl|rfl|rfl|rfl <;> decide

theorem fitRaise (p : legalShift h) (w x y : Nat) : FitsWord w (patch w h x y <<< h) := by
  rw [Nat.shiftLeft_eq]
  have e : stripe h * 2^h < 4294967296 := by
    rcases p with rfl|rfl|rfl|rfl|rfl <;> decide
  apply Nat.lt_of_le_of_lt _ (repeatSmall w e)
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ Nat.and_le_right

theorem fitTrans {q : Nat → Nat} (a : ∀ j, FitsWord w (q j)) {n : Nat} (hn : n≤5)
    (j : Nat) : FitsWord w (trans w q n j) := by
  induction n generalizing j with
  | zero => exact a _
  | succ n ih =>
    have p : legalShift (2^n) := by
      rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        unfold legalShift <;> decide
    rw [trans,pass]
    split
    · exact fitXor (ih (by omega) _) (fitRaise p _ _ _)
    · exact fitXor (ih (by omega) _) (fitPatch p _ _ _)

theorem fitUsed {d : Edit} (a : ∀ j, FitsWord d.w (rows d.s j)) : FitsWord d.w d.U :=
  fitAggregate (by decide : 31≤32) (fun j _ =>
    fitOr (a j) (fitTrans a (by decide : 5≤5) j))

end T31.Search.Packed
