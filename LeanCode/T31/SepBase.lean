module
public import T31.TwoCap

@[expose] public section
noncomputable section
namespace T31.Two
open Finset Zonal
open scoped RealInnerProductSpace

def serS : Int := 10000000000000000
def serP : List Int := [9021518594486572, 7118019544842080, 5365148206313302, 3836820920237547, 2576886492212050, 1599925109010330, 895159739257595, 431700612734089, 164510951433791, 39137295281512, 0, 0, 9029667903777, 13208418544831, 10649766531719, 5470195135737, 1378377647328, 0]
def serG : Int := 2341455668572184
def serX : Int := 1113877103911668754551067286547922686741510866027480451801560673315252726369306002564920119950530126899082595110740822097336109551117050292542153642510306198303709637294986560078826707091456
def serH : Int := 556938551955834377275533643273961343370755433013740225900780336657626363184653001282460059975265063449541297555370411048668054775558525146271076821255153099151854818647493280039413353545728
set_option maxHeartbeats 0
theorem ser_pos : posOn serX serH 37 (residO (pk serX) serS serP) 1024 0 [512, 640, 672, 688, 692, 696, 704, 768, 1024, 1152, 1184, 1216, 1280, 1312, 1344, 1408, 1536, 1600, 1632, 1664, 1728, 1760, 1792, 1920, 1936, 1952, 1984, 2016, 2048] = true := by decide +kernel
theorem ser_gain : posOn serX serH 37 (residO (pk serX) serS (11362974263058756 :: serP.tail)) 1000 0 [400] = true := by decide +kernel
theorem ser_big : 2 * 385530839 * serS < (31 * (31 * serP.headD 0 - sumI serP) + 2 * serG) * 1000000 := by decide +kernel

def pser : ℕ → ℝ := coefs serS serP

theorem ser_le {Y : Config} (hY : admissible Y) (i j : Label) (hij : i ≠ j) :
    hs 17 pser ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have hy := hY.2
  rw [pser, hs_serD _ _ 17 rfl, inner_eq_chord hy]
  have r2 := chord_le hy i j
  have r0 := chord_pos hY hij
  refine (resid_sound (X := serX) (H := serH) (by decide +kernel) (by decide) (by decide) (by norm_num) ser_pos r0 ?_ ?_).le
  · push_cast; positivity
  · simp only [last]; push_cast; linarith

theorem ser_le_near {Y : Config} (hY : admissible Y) (i j : Label) (hij : i ≠ j) (hr : ‖Y i - Y j‖ ≤ 0.400) :
    hs 17 pser ⟪Y i, Y j⟫ + serG / serS ≤ ‖Y i - Y j‖⁻¹ := by
  have hy := hY.2
  have r0 := chord_pos hY hij
  have a := (resid_sound (X := serX) (H := serH) (by decide +kernel) (by decide) (by decide) (by norm_num) ser_gain r0
    (by push_cast; positivity) (by simp only [last]; push_cast; linarith)).le
  rw [pser, hs_serD _ _ 17 rfl, inner_eq_chord hy]
  refine le_of_eq_of_le ?_ a
  rw [← add_div]
  congr 1
  simp only [serD, serP, List.length_cons, List.length_nil, List.tail_cons, sum_range_succ', List.getD_cons_succ,
    List.getD_cons_zero, serG]
  have z : ∀ x, Zonal.D 0 0 x = 1 := fun x => P_zero x
  simp only [z]
  push_cast
  ring

/-- The energy with one short chord. -/
theorem short_energy {Y : Config} (hY : admissible Y) {i j : Label} (hij : i ≠ j) (hr : ‖Y i - Y j‖ ≤ 0.400) :
    U < energy Y := by
  classical
  have S0 : (0 : ℝ) < serS := by norm_num [serS]
  have g0 : (0 : ℝ) ≤ serG / serS := by norm_num [serS, serG]
  have E := free_energy hY.2 univ 17 pser (fun _ => 0) (fun _ => 0)
    (fun l hl => pays_zero (by
      have hl' := mem_Icc.mp hl
      refine div_nonneg (Int.cast_nonneg ?_) S0.le
      have : ∀ l < 18, 0 ≤ serP.getD l 0 := by decide
      exact this l (by omega)))
    (fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then serG / serS else 0) (fun a b hab => by
      split_ifs with h
      · refine ser_le_near hY a b hab ?_
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hr
        · rw [norm_sub_rev]; exact hr
      · rw [add_zero]; exact ser_le hY a b hab)
  have G : 2 * (serG / serS : ℝ) ≤ ∑ a : Label, ∑ b ∈ univ.erase a,
      (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (serG / serS : ℝ) else 0) := by
    have p : ∀ a, 0 ≤ ∑ b ∈ univ.erase a, (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (serG / serS : ℝ) else 0) :=
      fun a => sum_nonneg fun b _ => by split_ifs <;> [exact g0; exact le_rfl]
    have q : ∀ a b, a ≠ b → (a = i ∧ b = j) ∨ (a = j ∧ b = i) → (serG / serS : ℝ) ≤
        ∑ b ∈ univ.erase a, (if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then (serG / serS : ℝ) else 0) := by
      intro a b hab h
      refine le_of_eq_of_le ?_ (single_le_sum (fun b _ => by split_ifs <;> [exact g0; exact le_rfl])
        (mem_erase.mpr ⟨hab.symm, mem_univ b⟩))
      rw [if_pos h]
    have s := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset Label)) fun a _ _ => p a
    rw [sum_pair hij] at s
    have := q i j hij (Or.inl ⟨rfl, rfl⟩)
    have := q j i hij.symm (Or.inr ⟨rfl, rfl⟩)
    linarith
  rw [← energy_double, card_univ, Fintype.card_fin] at E
  simp only [inner_zero_left, sum_const_zero, mul_zero, add_zero, sub_zero] at E
  have s1 : ∑ l ∈ range (17+1), pser l = (sumI serP : ℝ) / serS := by
    rw [sumI_eq, sum_div]; rfl
  have p0 : pser 0 = (serP.headD 0 : ℤ) / serS := rfl
  rw [s1, p0] at E
  have B : ((2 * 385530839 * serS : ℤ) : ℝ) < ((31 * (31 * serP.headD 0 - sumI serP) + 2 * serG) * 1000000 : ℤ) :=
    Int.cast_lt.mpr ser_big
  push_cast at B E
  have B' : 2 * U < 31 ^ 2 * ((serP.headD 0 : ℤ) / serS : ℝ) - 31 * ((sumI serP : ℤ) / serS) + 2 * (serG / serS) := by
    have : 31 ^ 2 * ((serP.headD 0 : ℤ) / serS : ℝ) - 31 * ((sumI serP : ℤ) / serS) + 2 * (serG / serS) =
      (31 * (31 * (serP.headD 0 : ℤ) - (sumI serP : ℤ)) + 2 * serG) / serS := by field_simp
    rw [this, lt_div_iff₀ S0, U]; linarith
  linarith

end T31.Two

-- The local theorem audit includes private lemmas.
