module
public import T31.Sum4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T31.One
open Finset Cert
noncomputable section

theorem sigma_range (f : ℕ → ℕ) (n : ℕ) : sigma f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sigma]
  | succ n ih =>
    rw [sigma,sum_range_succ,ih]
    exact Nat.add_comm _ _

theorem sigma_fin (f : ℕ → ℕ) (n : ℕ) : sigma f n = ∑ i : Fin n, f i := by
  rw [sigma_range,Fin.sum_univ_eq_sum_range]

theorem fetch (a w k : ℕ) : atN a w k = a / (2^w)^k % (2^w) := by
  change ((a >>> (w*k)) &&& ((1 <<< w)-1)) = _
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]

theorem fetch_lt (a w k : ℕ) : atN a w k < 2 ^ w := by
  rw [fetch]
  exact Nat.mod_lt _ (by positivity)

/-- Extract one coefficient of any sparse nonnegative polynomial, using a single
    bound on the sum of ALL coefficients, so even repeated keys are allowed. -/
theorem pick {ι : Type} [Fintype ι] (f p : ι → ℕ) {w : ℕ}
    (small : ∑ i, f i < 2^w) (k : ℕ) :
    atN (∑ i, f i * (2^w)^(p i)) w k = ∑ i, if p i = k then f i else 0 := by
  let B := 2^w
  let a := fun i => if p i < k then f i * B^(p i) else 0
  let b := fun i => if p i = k then f i else 0
  let c := fun i => if k < p i then f i * B^(p i - (k+1)) else 0
  have pieces (i : ι) : f i * B^(p i) = a i + B^k*(b i+B*c i) := by
    rcases lt_trichotomy (p i) k with h|h|h
    · simp [a,b,c,h,h.ne,not_lt.mpr h.le]
    · simp [a,b,c,h,mul_comm]
    simp only [a,b,c,if_neg (not_lt.mpr h.le),if_neg h.ne',if_pos h,zero_add]
    conv_lhs => rw [show p i = k+1 + (p i - (k+1)) by omega,pow_add,pow_succ]
    ring
  have pos : 0 < B := by unfold B; positivity
  have low : ∑ i, a i < B^k := by
    by_cases zero : k = 0
    · simp [a,zero]
    have r : ∑ i, a i ≤ ∑ i, f i * B^(k-1) := by
      refine sum_le_sum fun i _ => ?_
      unfold a
      split
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))
      exact Nat.zero_le _
    rw [← sum_mul] at r
    have rr := Nat.mul_lt_mul_of_pos_right small (show 0 < B^(k-1) by positivity)
    change _ < B * _ at rr
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)] at rr
    exact lt_of_le_of_lt r rr
  have mid : ∑ i, b i < B :=
    lt_of_le_of_lt (sum_le_sum (fun i _ => show b i ≤ f i by unfold b; split <;> omega)) small
  rw [fetch]
  change ((∑ i, f i * B^(p i)) / B^k) % B = ∑ i, b i
  simp_rw [pieces]
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,Nat.add_mul_div_left _ _ (pow_pos pos _),
    Nat.div_eq_of_lt low,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt mid]

def dataG (v : ℕ) (i : Label) := atN v 56 i
theorem rev_normal (v : ℕ) (flip : Bool) :
    revG v flip = ∑ i : Label, dataG v i * (2^128)^(if flip then 30-i.val else i.val) := by
  rw [revG,sigma_fin]
  refine sum_congr rfl fun i _ => ?_
  cases flip <;> simp [dataG,Nat.shiftLeft_eq,pow_mul]

theorem scalar_dot (v u : ℕ) :
    dotG (revG v false) (revG u true) = ∑ i : Label, dataG v i * dataG u i := by
  let f := fun t : Label × Label => dataG v t.1 * dataG u t.2
  let p := fun t : Label × Label => t.1.val + (30-t.2.val)
  have bd : ∑ t, f t < 2^128 := by
    have l : ∑ t, f t ≤ ∑ _ : Label × Label, (2:ℕ)^56 * 2^56 :=
      sum_le_sum fun t _ => Nat.mul_le_mul (fetch_lt _ _ _).le (fetch_lt _ _ _).le
    apply lt_of_le_of_lt l
    simp [Label]
  have key : revG v false * revG u true = ∑ t, f t * ((2:ℕ)^128)^(p t) := by
    rw [rev_normal,rev_normal,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [f,p,pow_add,Bool.false_eq_true,if_false,if_true]
    ring
  change atN (revG v false * revG u true) 128 30 = _
  rw [key,pick f p bd,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp [f,p,show i.val + (30-i.val) = 30 by omega]
  · intro j _ hj
    apply if_neg; intro h; apply hj; apply Fin.ext; change i.val + (30-j.val) = 30 at h; omega
  simp
end
end T31.One
