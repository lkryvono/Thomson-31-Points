module
public import T31.HarmData
public import T31.Rounding4
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 450000
namespace T31.One
open Finset Cert
noncomputable section

def pairN (f : ℕ → ℕ → ℕ) := sigma (fun j => sigma (fun i => f i j) j) 31
def hzN (d : Data) := sigma (at40 d.h) 31
def czN (d : Data) := pairN (fun i j => total.bindSquare (at40 d.C (pid i j)))
def idleN (d : Data) (q : ℕ) := bif Nat.ble (role d q) 1 then at40 d.A (q*d.k) else 0
def frN (d : Data) := pairN fun i j => idleN d (pid i j)
def ceilN (n d : ℕ) := (n+(d-1))/d
def angN (h : ℕ) := ceilN (h * 628318530718) unit
def balN (m c t : ℕ) := ceilN (m*(c+(155*unit-t)*unit)) (unit*unit)
def angRate (d : Data) (i : Label) := (at40 d.h i:ℝ) / scale

theorem unit_scale : (unit:ℝ) = scale := by unfold unit scale; norm_num
theorem scale_pos : 0 < scale := by unfold scale; positivity
theorem pid_center (d : Data) (i j : Label) :
    center d i j = ((at40 d.C (pid i j):ℝ)-unit)/scale := by
  unfold center Ball.Cert.Packed.entry
  push_cast
  rfl

theorem read_total {d : Data} (ht : total d = true) :
    frN d = d.free ∧ d.mu ≤ unit ∧ d.T ≤ 155*unit ∧
      Cert.diag d + 217 + 1860 + 38553083806400 + angN (hzN d) + balN d.mu (czN d) d.T ≤ d.free + d.debt := by
  unfold total at ht
  have v := unbind ht
  have w := unbind v
  have x := unbind w
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at x
  have hf : frN d = d.free := x.1.1.1
  refine ⟨hf,x.1.1.2,x.1.2,?_⟩
  rw [← hf]
  exact x.2

theorem pairN_cast (f : ℕ → ℕ → ℕ) :
    (pairN f:ℝ) = pairs (fun i j => (f i j:ℝ)) := by
  rw [pairN,sigma_fin,Nat.cast_sum,pairs,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sigma_range,Nat.cast_sum]
  let g := fun i : ℕ => if i < j.val then (f i j:ℝ) else 0
  change _ = ∑ i : Fin 31, g i.val
  rw [Fin.sum_univ_eq_sum_range]
  apply Eq.trans _ (sum_subset (show range j.val ⊆ range 31 from range_mono j.isLt.le)
      (f:=g) (by intro i _ h; simp [g,show ¬ i<j.val from fun t => h (mem_range.mpr t)]))
  exact sum_congr rfl fun i h => by simp [g,mem_range.mp h]

theorem square_cast (n : ℕ) :
    (total.bindSquare n:ℝ) = ((n:ℝ)-unit)^2 := by
  change (((n-unit+(unit-n))*(n-unit+(unit-n)):ℕ):ℝ) = _
  rcases le_total n unit with p|p
  · rw [Nat.sub_eq_zero_of_le p,zero_add,Nat.cast_mul,Nat.cast_sub p]
    ring
  rw [Nat.sub_eq_zero_of_le p,add_zero,Nat.cast_mul,Nat.cast_sub p]
  ring

theorem cz_cast (d : Data) :
    (czN d:ℝ) = scale^2 * pairs (fun i j => center d i j ^ 2) := by
  rw [czN,pairN_cast,← pairs_mul]
  congr 1
  funext i j
  rw [square_cast,pid_center,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ scale_pos.ne')]

theorem angle_paid (d : Data) :
    ∑ i, angRate d i * (2*Real.pi) ≤ (angN (hzN d):ℝ) / scale := by
  have a := ceil_div (hzN d * 628318530718) (by decide : 0 < unit)
  rw [Nat.cast_mul,unit_scale] at a
  have p : 2*Real.pi ≤ ((628318530718:ℕ):ℝ)/scale := by
    unfold scale; push_cast
    linarith only [Real.pi_lt_d20]
  have z := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg (α:=ℝ) (hzN d))
  rw [← mul_div_assoc] at z
  have y := div_le_div_of_nonneg_right (z.trans a) scale_pos.le
  change hzN d * (2*Real.pi) / scale ≤ (angN (hzN d):ℝ)/scale at y
  apply le_trans (le_of_eq ?_) y
  rw [hzN,sigma_fin,Nat.cast_sum,← sum_mul]
  simp only [angRate,← sum_div,div_mul_eq_mul_div]

theorem ball_paid {d : Data} (ht : d.T ≤ 155*unit) :
    debit d ≤ ((balN d.mu (czN d) d.T:ℝ)+1860)/scale := by
  have a := ceil_div (d.mu * (czN d+(155*unit-d.T)*unit)) (by decide : 0 < unit*unit)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_ofNat,unit_scale,cz_cast] at a
  unfold debit
  rw [add_div]
  apply add_le_add_left
  apply le_trans _ (div_le_div_of_nonneg_right a scale_pos.le)
  exact (by have p := scale_pos; field_simp; ring : _ = _).le

theorem balance_paid {q : B4.Pack} (ok : B4.check q = true) :
    cap + (harmonicData q.r.d (matrix_ok ok)).trace + debit q.r.d + ∑ i, angRate q.r.d i * (2*Real.pi) ≤
      (q.r.d.free:ℝ)/scale + q.r.d.debt/scale := by
  obtain ⟨_,_,ht,pay⟩ := read_total (total_ok ok)
  have pay' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr pay) scale_pos.le
  push_cast at pay'
  rw [trace_eq,show cap = 38553083806400/scale by unfold scale cap; norm_num]
  simp only [add_div] at pay'
  have b := ball_paid ht
  have a := angle_paid q.r.d
  simp only [add_div] at b ⊢
  linarith only [pay',b,a]
end
end T31.One
