module
public import T31.FixBase

@[expose] public section
namespace T31.One.Lane.Fix
open Cert
noncomputable section
set_option maxHeartbeats 850000

variable {a b : I} {x y : ℝ} {m n : ℕ}

theorem pd_lo {l t : ℕ} (u : val l * val t ≤ x) (bd : 0 ≤ (big:ℝ)+scale*x) :
    (pd l t : ℝ) ≤ scale*((big:ℝ)+scale*x) := by
  apply sub_lo (mul_nonneg scale_pos.le bd)
  push_cast
  norm_num [val,scale,unit] at u ⊢
  linarith only [u]

theorem pd_hi {l t : ℕ} (u : x ≤ val l * val t) :
    scale*((big:ℝ)+scale*x) ≤ (pd l t : ℝ) := by
  apply le_trans _ (sub_up ..)
  push_cast
  norm_num [val,scale,unit] at u ⊢
  linarith only [u]

theorem min_val (l r : ℕ) : minN l r = min l r := by
  change l-(l-r) = _;omega
theorem max_val (l r : ℕ) : maxN l r = max l r := by
  change l+(r-l) = _;omega

def ltSide (i : ℕ) (b : I) := bif Nat.ble big i then b.l else b.h
def rtSide (i : ℕ) (b : I) := bif Nat.ble big i then b.h else b.l

theorem signs (i : ℕ) (v : Enc b y) :
    val i * val (ltSide i b) ≤ val i*y ∧ val i*y ≤ val i * val (rtSide i b) := by
  unfold ltSide rtSide
  by_cases h : big ≤ i
  · have j : 0 ≤ val i := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) scale_pos.le
    rw [Nat.ble_eq_true_of_le h]
    exact ⟨mul_le_mul_of_nonneg_left v.lo j,mul_le_mul_of_nonneg_left v.hi j⟩
  have j : val i ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge h))) scale_pos.le
  rw [show Nat.ble big i = false from Bool.eq_false_iff.mpr (fun z => h (Nat.le_of_ble_eq_true z))]
  exact ⟨mul_le_mul_of_nonpos_left v.hi j,mul_le_mul_of_nonpos_left v.lo j⟩

theorem Enc.mul (u : Enc a x) (v : Enc b y) (bd : 0 ≤ (big:ℝ)+scale*(x*y)) :
    Enc (Cert.mulI a b) (x*y) := by
  let L := minN (pd a.l (ltSide a.l b)) (pd a.h (ltSide a.h b))
  let H := maxN (pd a.l (rtSide a.l b)) (pd a.h (rtSide a.h b))
  have p : (L:ℝ) ≤ scale*((big:ℝ)+scale*(x*y)) ∧ scale*((big:ℝ)+scale*(x*y)) ≤ (H:ℝ) := by
    unfold L H
    rw [min_val,max_val]
    rcases le_total 0 y with t|t
    · exact ⟨le_trans (Nat.cast_le.mpr (min_le_left ..))
        (pd_lo ((signs a.l v).1.trans (mul_le_mul_of_nonneg_right u.lo t)) bd),
        le_trans (pd_hi ((mul_le_mul_of_nonneg_right u.hi t).trans (signs a.h v).2))
          (Nat.cast_le.mpr (le_max_right ..))⟩
    exact ⟨le_trans (Nat.cast_le.mpr (min_le_right ..))
        (pd_lo ((signs a.h v).1.trans (mul_le_mul_of_nonpos_right u.hi t)) bd),
        le_trans (pd_hi ((mul_le_mul_of_nonpos_right u.lo t).trans (signs a.l v).2))
          (Nat.cast_le.mpr (le_max_left ..))⟩
  constructor
  · change val (L/unit) ≤ x*y
    rw [val,div_le_iff₀ scale_pos]
    have w := (floor_le L unit).trans p.1
    rw [show (unit:ℝ)=scale by norm_num [scale,unit],mul_comm scale] at w
    linarith only [(le_of_mul_le_mul_right w scale_pos)]
  · change x*y ≤ val ((H+(unit-1))/unit)
    rw [val,le_div_iff₀ scale_pos]
    have w := p.2.trans (le_ceil H unit (by decide))
    rw [show (unit:ℝ)=scale by norm_num [scale,unit],mul_comm scale] at w
    linarith only [(le_of_mul_le_mul_right w scale_pos)]

theorem E.mul (u : E a x m) (v : E b y n) (sm : m*n ≤ 10^44 := by decide) :
    E (Cert.mulI a b) (x*y) (m*n) := by
  have p : |x*y| ≤ ((m*n:ℕ):ℝ) := by
    rw [Nat.cast_mul,abs_mul]
    exact mul_le_mul u.cap v.cap (abs_nonneg _) (Nat.cast_nonneg _)
  exact ⟨u.toEnc.mul v.toEnc (nonneg p sm),p⟩
end
end T31.One.Lane.Fix

-- The local theorem audit includes private lemmas.
