module
public import T31.Trial16

@[expose] public section
namespace T31.Lanes.Scatter
open Speed CAP
set_option maxRecDepth 8192
noncomputable section

def front (w u x : ℕ) := x % (1 <<< (w*u))
def tail (w u x : ℕ) := x >>> (w*u)
theorem first (w u x i : ℕ) (h : i<u) : field (front w u x) w i = field x w i := by
  rw [front,Nat.shiftLeft_eq,one_mul]
  exact slot_mod _ _ _ _ h
theorem last (w u x i : ℕ) : field (tail w u x) w i = field x w (u+i) := by
  rw [tail,Nat.shiftRight_eq_div_pow]
  exact slot_div _ _ _ _
theorem gather_front (n T I R m : ℕ) :
    gather n T (front 16 m I) (front 96 m R) m = gather n T I R m := by
  suffices ∀ k≤m, gather n T (front 16 m I) (front 96 m R) k = gather n T I R k from
    this m (le_refl _)
  intro k
  induction k with
  | zero => intro;rfl
  | succ k ih =>
    intro h
    rw [gather,gather,first 16 _ _ _ h,first 96 _ _ _ h,ih (by omega)]
theorem gather_halves (n T I R u v : ℕ) :
    gather n T I R (u+v) =
    (gather n T (tail 16 u I) (tail 96 u R) v ||| gather n T (front 16 u I) (front 96 u R) u) := by
  rw [gather_front]
  induction v with
  | zero => simp [gather]
  | succ v ih =>
    rw [← Nat.add_assoc u v 1,gather,ih,gather,last,last]
    exact (Nat.or_assoc ..).symm

/-- On each bounded list of child labels, rebase the comparison to
a local table. Bit zero propagates an invalid comparison. -/
def mark (n base size piece I R : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 =>
   let i := field I 16 k
   let x := Nat.sub i base
   let a := if Nat.blt i n && Nat.ble base i && Nat.blt x size &&
        Nat.beq (field piece 96 x) (field R 96 k)
     then Nat.shiftLeft 1 (Nat.add 95 (Nat.mul 96 x)) else 1
   Nat.lor a (mark n base size piece I R k)

def part (n T I R m : ℕ) :=
  let base := field I 16 0
  let size := Nat.sub (Nat.add 1 (field I 16 (Nat.sub m 1))) base
  let z := mark n base size (front 96 size (tail 96 base T)) I R m
  if z.testBit 0 then 1 else Nat.shiftLeft z (Nat.mul 96 base)
theorem or_clear {u v : ℕ} (h : (Nat.lor u v).testBit 0 = false) :
    u.testBit 0 = false ∧ v.testBit 0 = false := by
  change (u ||| v).testBit 0 = false at h
  simpa only [Nat.testBit_or,Bool.or_eq_false_iff] using h

theorem shift (n T I R base size m : ℕ)
    (h : (mark n base size (front 96 size (tail 96 base T)) I R m).testBit 0 = false) :
    (mark n base size (front 96 size (tail 96 base T)) I R m <<< (96*base)) = gather n T I R m := by
  induction m with
  | zero => simp [mark,gather]
  | succ k ih =>
    rw [mark] at h ⊢
    obtain ⟨hb,hk⟩ := or_clear h
    split at hb
    · rename_i e
      rw [if_pos e]
      simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at e
      obtain ⟨⟨⟨l,g⟩,s⟩,u⟩ := e
      rw [first _ _ _ _ s,last,show base+(Nat.sub (field I 16 k) base)=field I 16 k from Nat.add_sub_of_le g] at u
      rw [gather, if_pos (by simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq]; exact ⟨l,u⟩)]
      have aux (a b : ℕ) : Nat.lor a b = a ||| b := rfl
      rw [aux,aux]
      rw [Nat.shiftLeft_or_distrib,ih hk]
      congr 1
      change ((1:ℕ) <<< (95 + 96*(field I 16 k - base))) <<< (96*base) = (1:ℕ) <<< (95+96*field I 16 k)
      rw [← Nat.shiftLeft_add,show 95 + 96*(field I 16 k - base) + 96*base=95+96*field I 16 k by omega]
    · contradiction

theorem part_ok (n T I R m : ℕ) (h : (part n T I R m).testBit 0 = false) :
    part n T I R m = gather n T I R m := by
  unfold part at h ⊢
  dsimp only at h ⊢
  split
  · rename_i hbad
    rw [if_pos hbad] at h
    contradiction
  · rename_i e; exact shift _ _ _ _ _ _ _ (Bool.eq_false_iff.mpr e)

def packed (n T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
 | 0,I,R,m => part n T I R m
 | d+1,I,R,m =>
   if Nat.ble m 96 then part n T I R m else
   let u := Nat.div m 2
   Nat.lor (packed n T d (tail 16 u I) (tail 96 u R) (Nat.sub m u))
     (packed n T d (front 16 u I) (front 96 u R) u)
theorem packed_eq (n T d I R m : ℕ) (h : (packed n T d I R m).testBit 0 = false) :
    packed n T d I R m = gather n T I R m := by
  induction d generalizing I R m with
  | zero => exact part_ok n T I R m h
  | succ d ih =>
    rw [packed] at h ⊢
    split
    · rename_i yes;rw [if_pos yes] at h; exact part_ok _ _ _ _ _ h
    · rename_i no;rw [if_neg no] at h
      obtain ⟨a,b⟩ := or_clear h
      dsimp only
      rw [ih _ _ _ a,ih _ _ _ b]
      exact (gather_halves n T I R (m/2) (m-m/2)).symm.trans
        (by rw [Nat.add_sub_of_le (Nat.div_le_self _ _)])
end
end T31.Lanes.Scatter
