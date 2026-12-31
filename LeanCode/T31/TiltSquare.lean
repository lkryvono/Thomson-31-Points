module
public import T31.RedGate
public import T31.TiltCell
public import T31.FastBridge16
@[expose] public section
noncomputable section
namespace T31.Lanes.Tilt
open CAP Speed G16.Red
set_option maxRecDepth 8192
def digit (Q k i : ℕ) := cut (slot 96 (Q >>> k) i) 0 4
theorem dlt (Q k i : ℕ) : digit Q k i < 16 := cut_lt .. 
theorem digits (n Q k : ℕ) :
    G16.Speed.F.col n Q k 4 = packSum 96 n (digit Q k) := by
  exact col (Q >>> k) (b:=0) (w:=4) (by decide)
def bits (f : ℕ → ℕ) (b i : ℕ) := cut (f i) b 1
theorem bitsEq (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 16) (b : ℕ) (hb : b + 1 ≤ 96) :
    G16.Speed.F.col n (packSum 96 n f) b 1 = packSum 96 n (bits f b) := by
  rw [show G16.Speed.F.col = Speed.F.col from rfl, col _ hb]
  apply packSum_congr
  intro i hi
  rw [slot_packSum _ _ _ (fun j _ => (hf j).trans (by decide)) _ hi]
  rfl
theorem andBits (n : ℕ) (f : ℕ → ℕ) (b c : ℕ) :
    Nat.land (packSum 96 n (bits f b)) (packSum 96 n (bits f c)) =
    packSum 96 n (fun i => Nat.land (bits f b i) (bits f c i)) := by
  have sm : ∀ j, ∀ i<n, bits f j i < 2^96 := fun _ _ _ => (cut_lt ..).trans (by decide)
  change (packSum 96 n (bits f b) &&& packSum 96 n (bits f c)) = _
  rw [← packSum_slot 96 n (_ &&& _) (Nat.and_le_left.trans_lt (packSum_lt 96 n _ (sm b)))]
  apply packSum_congr
  intro i hi
  rw [slot_and,slot_packSum _ _ _ (sm b) _ hi,slot_packSum _ _ _ (sm c) _ hi]
  rfl
def poly (v : ℕ) := polynomial (cut v 0 1) (cut v 1 1) (cut v 2 1) (cut v 3 1)
theorem small_poly (v : ℕ) (h : v<16) : poly v = v*v ∧ 16*v ≤ 64+v*v := by
  exact (show ∀ x : Fin 16, poly x = x.val*x.val ∧ 16*x.val ≤ 64+x.val*x.val by decide +kernel) ⟨v,h⟩
theorem polyEq (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f i < 16) :
    polynomial (packSum 96 n (bits f 0)) (packSum 96 n (bits f 1))
      (packSum 96 n (bits f 2)) (packSum 96 n (bits f 3)) = packSum 96 n (fun i => f i*f i) := by
  simp only [polynomial,andBits,Nat.add_eq,Nat.mul_eq,← packSum_add,← packSum_mul]
  apply packSum_congr
  intro i _
  exact (small_poly _ (hf i)).1
def choose (s : Sides) (v : Bool) := if v then s.r else s.l
def sq (q : ℕ) (v : Bool) := if v then 64+q*q-16*q else q*q
theorem sq_le (q : ℕ) (h : q<16) (v : Bool) : sq q v ≤ 225 := by
  exact (show ∀ x : Fin 16, ∀ y, sq x y ≤ 225 by decide +kernel) ⟨q,h⟩ v
theorem sq_due (d q : ℕ) (h : q<16) (v : Bool) :
    Face.P16.due d q v = ((d*sq q v:ℕ):ℝ)/128 := by
  cases v <;> simp only [sq,Face.P16.due, Bool.false_eq_true, ↓reduceIte]
  · push_cast; ring
  · rw [Nat.cast_mul,Nat.cast_sub (small_poly q h).2]; push_cast; ring
theorem squareEq (n Q k D : ℕ) (v : Bool) :
    choose (square n Q k D) v = packSum 96 n (fun i => D*sq (digit Q k i) v) := by
  have h := dlt Q k
  have aux : ∀ i<n, 16*digit Q k i ≤ 64+digit Q k i*digit Q k i := fun i _ => (small_poly _ (h i)).2
  cases v <;> simp only [choose,square,digits,bitsEq n _ h 0 (by decide),bitsEq n _ h 1 (by decide),
    bitsEq n _ h 2 (by decide),bitsEq n _ h 3 (by decide),polyEq n _ h, Bool.false_eq_true,↓reduceIte]
  · exact (packSum_mul ..).symm
  · change D * (64 * Speed.F.ones n + _ - 16 * _) = _
    rw [ones96,← packSum_mul,← packSum_add,← packSum_mul]
    simp only [mul_one]
    rw [packSum_sub _ _ _ _ aux,← packSum_mul]
    rfl
end T31.Lanes.Tilt
