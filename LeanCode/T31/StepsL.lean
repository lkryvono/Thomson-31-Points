module
public import T31.LongStep
public import T31.TwoStripSound
public import T31.Separation31
public import T31.SpreadPlane
public import T31.PlaneL0
public import T31.PlaneL1
public import T31.PlaneL2
public import T31.PlaneL3
public import T31.PlaneL4
public import T31.PlaneL5
public import T31.PlaneL6

@[expose] public section

namespace T31.Two
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def planeL : Series := ⟨planeLS, planeLP, planeLW⟩
theorem planeLGood : planeL.OK := by
  constructor <;> decide +kernel

theorem planeLMinorant {Y : Config} (hy : admissible Y) (sep : Separated Y)
    (i j : Label) (ij : i ≠ j) : hs 17 planeL.p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have t := sep i j ij
  rw [chord] at t
  change hs 17 (coefs planeLS planeLP) _ ≤ _
  rw [hs_serD _ _ 17 rfl,inner_eq_chord hy.2]
  refine (resid_sound (X := 1113877103911668754551067286547922686741510866027480451801560673315252726369306002564920119950530126899082595110740822097336109551117050292542153642510306198303709637294986560078826707091456) (H := 556938551955834377275533643273961343370755433013740225900780336657626363184653001282460059975265063449541297555370411048668054775558525146271076821255153099151854818647493280039413353545728) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) planeLres (chord_pos hy ij) ?_ ?_).le
  · push_cast; linarith
  · simp only [last]; push_cast; linarith [chord_le hy.2 i j]

theorem nL0Good : NodeOK nL0 := by
  apply NodeOK.stripped (ss := [nL0r0, nL0r1, nL0r2, nL0r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL0r0ok, by decide +kernel, nL0r1ok, by decide +kernel, nL0r2ok, by decide +kernel, nL0r3ok, by decide +kernel⟩

theorem nL1Good : NodeOK nL1 := by
  apply NodeOK.stripped (ss := [nL1r0, nL1r1, nL1r2, nL1r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL1r0ok, by decide +kernel, nL1r1ok, by decide +kernel, nL1r2ok, by decide +kernel, nL1r3ok, by decide +kernel⟩
theorem nL1step : longStepOK nL1 nL0 (10623/10000) (913/1000000) (568505593922/2^60)
    (2008) 32768 65092 (4210) 32768 65092 = true := by decide +kernel

theorem nL2Good : NodeOK nL2 := by
  apply NodeOK.stripped (ss := [nL2r0, nL2r1, nL2r2, nL2r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL2r0ok, by decide +kernel, nL2r1ok, by decide +kernel, nL2r2ok, by decide +kernel, nL2r3ok, by decide +kernel⟩
theorem nL2step : longStepOK nL2 nL1 (10623/10000) (667/1000000) (302526602809/2^60)
    (1976) 32768 65186 (2008) 32768 65092 = true := by decide +kernel

theorem nL3Good : NodeOK nL3 := by
  apply NodeOK.stripped (ss := [nL3r0, nL3r1, nL3r2, nL3r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL3r0ok, by decide +kernel, nL3r1ok, by decide +kernel, nL3r2ok, by decide +kernel, nL3r3ok, by decide +kernel⟩
theorem nL3step : longStepOK nL3 nL2 (10623/10000) (655/1000000) (302526602809/2^60)
    (1613) 32768 65255 (1976) 32768 65186 = true := by decide +kernel

theorem nL4Good : NodeOK nL4 := by
  apply NodeOK.stripped (ss := [nL4r0, nL4r1, nL4r2, nL4r3, nL4r4])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL4r0ok, by decide +kernel, nL4r1ok, by decide +kernel, nL4r2ok, by decide +kernel, nL4r3ok, by decide +kernel, nL4r4ok, by decide +kernel⟩
theorem nL4step : longStepOK nL4 nL3 (10623/10000) (686/1000000) (320051009679/2^60)
    (1539) 32768 65323 (1613) 32768 65255 = true := by decide +kernel

theorem nL5Good : NodeOK nL5 := by
  apply NodeOK.stripped (ss := [nL5r0, nL5r1, nL5r2, nL5r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL5r0ok, by decide +kernel, nL5r1ok, by decide +kernel, nL5r2ok, by decide +kernel, nL5r3ok, by decide +kernel⟩
theorem nL5step : longStepOK nL5 nL4 (10623/10000) (684/1000000) (320051009679/2^60)
    (1154) 32768 65394 (1539) 32768 65323 = true := by decide +kernel

theorem nL6Good : NodeOK nL6 := by
  apply NodeOK.stripped (ss := [nL6r0, nL6r1, nL6r2, nL6r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL6r0ok, by decide +kernel, nL6r1ok, by decide +kernel, nL6r2ok, by decide +kernel, nL6r3ok, by decide +kernel⟩
theorem nL6step : longStepOK nL6 nL5 (10623/10000) (715/1000000) (347951710091/2^60)
    (3116) 32768 65465 (1154) 32768 65394 = true := by decide +kernel

theorem planeLExclude {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U)
    {n : V} (hn : ‖n‖ = 1) {H : ℝ} (top : ∀ i, ⟪n,Y i⟫ ≤ H)
    (a : Fin 2 → Label) (inj : Function.Injective a) (onA : ∀ j, ⟪n,Y (a j)⟫ = H)
    (side : ∀ j, 10623/10000 ≤ ‖Y (a j) - Y (a (j+1))‖)
    (lo : ((2628555 : ℝ) / 3110717) ≤ H) (hi : H ≤ ((1049972 : ℝ) / 1239197)) : False := by
  have sp := separation31 hy hu
  have sep : ∀ i j, i ≠ j → 519/1000 ≤ ‖Y i - Y j‖ := by
    intro i j ij
    have := sp i j ij
    rw [chord] at this
    linarith
  have side' : ∀ j, ((10623/10000 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    push_cast; exact side
  rcases le_total H ((170999 : ℝ) / 202249) with hi1 | lo1
  · refine longStep hy hu sep hn a inj top onA side' nL1Good nL0Good planeLGood (planeLMinorant hy.1 sp)
      nL1side nL0side nL1step lo hi1
  rcases le_total H ((43555 : ℝ) / 51493) with hi2 | lo2
  · refine longStep hy hu sep hn a inj top onA side' nL2Good nL1Good planeLGood (planeLMinorant hy.1 sp)
      nL2side nL1side nL2step lo1 hi2
  rcases le_total H ((177471 : ℝ) / 209729) with hi3 | lo3
  · refine longStep hy hu sep hn a inj top onA side' nL3Good nL2Good planeLGood (planeLMinorant hy.1 sp)
      nL3side nL2side nL3step lo2 hi3
  rcases le_total H ((140895 : ℝ) / 166433) with hi4 | lo4
  · refine longStep hy hu sep hn a inj top onA side' nL4Good nL3Good planeLGood (planeLMinorant hy.1 sp)
      nL4side nL3side nL4step lo3 hi4
  rcases le_total H ((771193 : ℝ) / 910585) with hi5 | lo5
  · refine longStep hy hu sep hn a inj top onA side' nL5Good nL4Good planeLGood (planeLMinorant hy.1 sp)
      nL5side nL4side nL5step lo4 hi5
  refine longStep hy hu sep hn a inj top onA side' nL6Good nL5Good planeLGood (planeLMinorant hy.1 sp)
    nL6side nL5side nL6step lo5 hi
end T31.Two

-- The local theorem audit includes private lemmas.
