module
public import T31.TwoTab
public import T31.TwoCap

@[expose] public section
noncomputable section
namespace T31.Two
open Finset Zonal
theorem tab_length (n : ℕ) (f : ℕ → ℤ) : (tab n f).length = n := by simp [tab]

theorem tab_getD {n l : ℕ} (hl : l < n) (f : ℕ → ℤ) : (tab n f).getD l 0 = f l := by
  simp [tab, List.getD_eq_getElem?_getD, hl]

theorem serD_tab (f : ℕ → ℤ) (t : ℝ) :
    serD 0 (tab 18 f) t = f 0 + ∑ l ∈ Icc 1 17, (f l : ℝ) * P l t := by
  rw [serD, tab_length, sum_range_succ', sum_Icc_shift, add_comm, tab_getD (by norm_num),
    show Zonal.D 0 0 t = 1 from P_zero t, mul_one]
  refine congrArg _ ?_
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]; rfl

theorem sumI_tab (f : ℕ → ℤ) : (sumI (tab 18 f) : ℝ) = f 0 + ∑ l ∈ Icc 1 17, (f l : ℝ) := by
  rw [sumI_eq, tab_length, sum_range_succ', sum_Icc_shift, add_comm, tab_getD (by norm_num)]
  refine congrArg _ ?_
  exact sum_congr rfl fun l hl => by rw [tab_getD (by have := mem_range.mp hl; omega)]

theorem serD_18 {h : List ℤ} (hh : h.length = 18) (t : ℝ) :
    serD 0 h t = h.getD 0 0 + ∑ l ∈ Icc 1 17, (h.getD l 0 : ℝ) * P l t := by
  rw [serD, hh, sum_range_succ', sum_Icc_shift, add_comm, show Zonal.D 0 0 t = 1 from P_zero t, mul_one]
  exact congrArg _ (sum_congr rfl fun l _ => rfl)

theorem sumI_18 {h : List ℤ} (hh : h.length = 18) : (sumI h : ℝ) = ∑ l ∈ range 18, (h.getD l 0 : ℝ) := by
  rw [sumI_eq, hh]

end T31.Two

-- The local theorem audit includes private lemmas.
