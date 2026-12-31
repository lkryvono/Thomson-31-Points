module
public import T31.Ddecode

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Z Cert.Z
noncomputable section

theorem shared_of_rows (rows : ∀ i, i < 1149 → TableRow i) : SharedRadial := by
  intro i hi u p q
  obtain ⟨r,s,t⟩ := rows i (by omega)
  obtain ⟨R,S,T⟩ := rows (i+1) (by omega)
  have w : radius (i+1) - radius i = 1/1000 := by unfold radius;push_cast;ring
  have a : radius i < radius (i+1) := by linarith
  have l : 0.852 ≤ radius i := by unfold radius; linarith [Nat.cast_nonneg (α:=ℝ) i]
  have b : radius (i+1) ≤ 2 := by
    have H : (i:ℝ) ≤ 1147 := by exact_mod_cast (show i≤1147 by omega)
    unfold radius;push_cast; linarith
  refine ⟨interpInv a l p q (by rw [w];exact r) (by rw [w];exact R),interpSquare p q (by rw [w];exact s) (by rw [w];exact S),?_⟩
  intro j hj
  obtain ⟨y,z⟩ := t j hj
  obtain ⟨Y,Z1⟩ := T j hj
  let m := min (amount i j) (amount (i+1) j)
  have c : charge i j ≤ m := by
    unfold charge m
    rw [min_eq_left (show i+1 ≤ 1148 by omega)]
    exact min_le_min le_rfl (min_le_right ..)
  have C : charge (i+1) j ≤ m := by
    unfold charge m
    rw [show Nat.sub (i+1) 1 = i from Nat.add_sub_cancel i 1]
    exact le_min ((min_le_right ..).trans (min_le_left ..)) (min_le_left ..)
  have e : (m:ℝ) ≤ amount i j := Nat.cast_le.mpr (min_le_left ..)
  have E : (m:ℝ) ≤ amount (i+1) j := Nat.cast_le.mpr (min_le_right ..)
  refine interpP (j+1) (v:=8000000*(m:ℝ)/scale) a (by linarith) b p q (by unfold scale;positivity) ?_ ?_ ?_ ?_
  · rw [w]
    unfold scale at z ⊢
    linarith only [z,Nat.cast_le (α:=ℝ) |>.mpr c]
  · rw [w]
    unfold scale at Z1 ⊢
    linarith only [Z1,Nat.cast_le (α:=ℝ) |>.mpr C]
  · rw [w]
    unfold scale at y ⊢
    linarith only [y,e]
  rw [w]
  unfold scale at Y ⊢
  linarith only [Y,E]
end
end T31.One.Lane
