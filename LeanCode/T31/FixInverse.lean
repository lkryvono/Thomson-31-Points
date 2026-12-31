module
public import T31.FixSquare

@[expose] public section
namespace T31.One.Lane.Fix
open Cert Face
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {a b : I} {x : ℝ} {m n : ℕ}

theorem val_pos {i : ℕ} (h : big < i) : 0 < val i :=
  div_pos (sub_pos.mpr (Nat.cast_lt.mpr h)) scale_pos

theorem val_raw {i : ℕ} (h : big ≤ i) : val i = ((i-big:ℕ):ℝ)/scale := by
  rw [val,Nat.cast_sub h]

theorem val_le {i j : ℕ} (h : val i ≤ val j) : i ≤ j := by
  rw [val,val,div_le_div_iff_of_pos_right scale_pos,sub_le_sub_iff_right] at h
  exact Nat.cast_le.mp h

theorem Enc.inv (u : Enc a x) (h : big < a.l) : Enc (inverse a) x⁻¹ := by
  have p := val_pos h
  have e := lt_of_lt_of_le h (val_le (u.lo.trans u.hi))
  have hi := inv_anti₀ (p.trans_le u.lo) u.hi
  have lo := inv_anti₀ p u.lo
  have t : 0 < (↑(a.h-big):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt e)
  have s : 0 < (↑(a.l-big):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
  constructor
  · apply le_trans _ hi
    change val (big+unit*unit/(a.h-big)) ≤ _
    rw [val_big,val_raw e.le,inv_div,div_le_div_iff₀ scale_pos t]
    have w := floor_le (unit*unit) (a.h-big)
    rwa [Nat.cast_mul,unit_cast] at w
  · apply le_trans lo
    change _ ≤ val (big+(unit*unit+a.l-big-1)/(a.l-big))
    rw [val_big,val_raw h.le,inv_div,div_le_div_iff₀ s scale_pos]
    have w := le_ceil (unit*unit) (a.l-big) (Nat.sub_pos_of_lt h)
    rw [Nat.cast_mul,unit_cast,show unit*unit+(a.l-big-1) = unit*unit+a.l-big-1 by omega] at w
    exact w

theorem E.inv (u : E a x m) (h : big < a.l) (cap : 1 ≤ (n:ℝ)*x) :
    E (inverse a) x⁻¹ n := by
  have v := (val_pos h).trans_le u.lo
  refine ⟨u.toEnc.inv h,?_⟩
  rw [abs_of_pos (inv_pos.mpr v),← one_div,div_le_iff₀ v]
  exact cap

theorem Enc.root (u : Enc a x) (ok : rootOK a b = true) :
    big < b.l ∧ 0 < x ∧ Enc b (Real.sqrt x) := by
  simp only [rootOK,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨p,q⟩,s⟩,t⟩ := ok
  change 1 ≤ b.l-big at p
  change b.l-big ≤ b.h-big at q
  have vl : big < b.l := by omega
  have vh : big < b.h := by omega
  have l : val b.l ^ 2 ≤ val a.l := by
    have d := (Nat.cast_le (α:=ℝ)).mpr s
    change (↑((b.l-big)*(b.l-big)+big*unit):ℝ) ≤ ↑(a.l*unit) at d
    rw [val_raw vl.le,val]
    simp only [Nat.cast_add,Nat.cast_mul,unit_cast] at d
    unfold scale at d ⊢
    linarith only [d]
  have r : val a.h ≤ val b.h ^ 2 := by
    have d := (Nat.cast_le (α:=ℝ)).mpr t
    change (↑(a.h*unit):ℝ) ≤ ↑((b.h-big)*(b.h-big)+big*unit) at d
    rw [val_raw vh.le,val]
    simp only [Nat.cast_add,Nat.cast_mul,unit_cast] at d
    unfold scale at d ⊢
    linarith only [d]
  have z := l.trans u.lo
  have h := (sq_pos_of_pos (val_pos vl)).trans_le z
  exact ⟨vl,h,Real.le_sqrt_of_sq_le z,(Real.sqrt_le_iff.mpr ⟨(val_pos vh).le,u.hi.trans r⟩)⟩
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
