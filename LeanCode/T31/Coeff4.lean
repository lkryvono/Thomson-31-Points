module
public import T31.Sparse4

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

abbrev T24 := Fin 24
def scalarM (d : Data) (dr l : ℕ) :=
  if l<7 then em d (pid (field d (dr/2) 0) (field d (dr/2) 1)) l else at40 d.tail (l-7)
theorem boundM (d : Data) (dr i : ℕ) : scalarM d dr i < 2^40 := by
  unfold scalarM
  split <;> exact fetch_lt ..

theorem coef_eq (d : Data) (dr : ℕ) :
    coeff d dr = ∑ i : T24, (2^104)^(i.val) * scalarM d dr i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2^104)^i * scalarM d dr i),
     show 24 = 7+17 from rfl,sum_range_add]
  unfold coeff
  dsimp only
  rw [sigma_range,sigma_range]
  rw [show Nat.shiftLeft = (fun x n : ℕ => x <<< n) from rfl,show Nat.mul = (fun x n : ℕ => x*n) from rfl]
  refine congrArg₂ Nat.add ?_ ?_
  · apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp only [scalarM,this,if_true,Nat.shiftLeft_eq,pow_mul]
    exact Nat.mul_comm .. 
  apply sum_congr rfl
  intro i _
  simp only [scalarM,if_neg (show ¬ 7+i<7 by omega),Nat.add_sub_cancel_left,
    Nat.shiftLeft_eq,show Nat.add i 7=7+i from Nat.add_comm ..,pow_mul]
  exact Nat.mul_comm ..

theorem coef_dot (d : Data) (dr : ℕ) (g : ℕ → ℕ) (sm : ∀ i, i<24 → g i ≤ 2^48) :
    Parts (coeff d dr * pack 104 24 g) (∑ i : T24, scalarM d dr i * g (23-i.val)) := by
  let f := fun t : T24 × T24 => scalarM d dr t.1 * g t.2
  let p := fun t : T24 × T24 => t.1.val+t.2.val
  have bd : ∑ t, f t < 2^103 := by
    have l : ∑ t, f t ≤ ∑ _ : T24 × T24, (2:ℕ)^40 * 2^48 :=
      sum_le_sum fun t _ => Nat.mul_le_mul (boundM ..).le (sm t.2 t.2.isLt)
    exact lt_of_le_of_lt l (by simp [T24])
  have e : coeff d dr * pack 104 24 g = ∑ t, (2^104)^(p t) * f t := by
    rw [coef_eq,pack,← Fin.sum_univ_eq_sum_range,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [f,p,pow_add]
    ring
  rw [e]
  have z := separate f p bd
  apply Eq.mp _ z
  refine congrArg (Parts _) ?_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (⟨23-i.val,by omega⟩ : T24)]
  · simp [f,p,show i.val + (23-i.val) = 23 by omega]
  · intro j _ hj
    apply if_neg
    intro h
    apply hj
    apply Fin.ext
    change i.val + j.val = 23 at h
    simp only
    omega
  simp

end
end T31.One.Lane
