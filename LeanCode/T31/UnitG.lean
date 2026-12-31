module
public import T31.Digits

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
open Finset Cert
noncomputable section

def copy1 := (Nat.pred (Nat.pow 2 (56*31))) / (Nat.pred (Nat.pow 2 56))
theorem ones_ok : revG copy1 false = unitV ∧ revG copy1 true = unitV ∧
    every (fun i => Nat.beq (atN copy1 56 i) 1) 31 = true := by decide +kernel

theorem ones_val (i : Label) : dataG copy1 i = 1 :=
  Nat.eq_of_beq_eq_true (forall_ok ones_ok.2.2 i i.isLt)

theorem scalar_row (v : ℕ) :
    dotG (revG v false) unitV = ∑ i : Label, dataG v i := by
  rw [← ones_ok.2.1,scalar_dot]
  simp [ones_val]
theorem scalar_col (v : ℕ) :
    dotG unitV (revG v true) = ∑ i : Label, dataG v i := by
  rw [← ones_ok.1,scalar_dot]
  simp [ones_val]

def centered (v : ℕ) (i : Label) := (dataG v i:ℝ) - pad
theorem center_eq (v u : ℕ) :
    (dotG (revG v false) (revG u true):ℝ) + 31*pad*pad -
      pad*(dotG (revG v false) unitV + (dotG unitV (revG u true):ℝ)) =
    ∑ i, centered v i * centered u i := by
  rw [scalar_dot,scalar_row,scalar_col]
  push_cast
  let f := fun i : Label => (dataG v i:ℝ)*(dataG u i:ℝ) + pad*(pad:ℝ) -
      pad*((dataG v i:ℝ)+dataG u i)
  have e : ∑ i, f i = ∑ i, centered v i * centered u i :=
    sum_congr rfl fun i _ => by unfold f centered; ring
  rw [← e]
  simp only [f,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Label]
  push_cast
  ring
end
end T31.One
