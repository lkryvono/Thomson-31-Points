module
public import T31.TwoStep
public import T31.TwoStripSound
public import T31.Separation31
public import T31.SpreadPlane
public import T31.PlaneC0
public import T31.PlaneC1
public import T31.PlaneC2
public import T31.PlaneC3
public import T31.PlaneC4
public import T31.PlaneC5
public import T31.PlaneC6

@[expose] public section

namespace T31.Two
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def planeC : Series := ⟨planeCS, planeCP, planeCW⟩
theorem planeCGood : planeC.OK := by
  constructor <;> decide +kernel

theorem planeCMinorant {Y : Config} (hy : admissible Y) (sep : Separated Y)
    (i j : Label) (ij : i ≠ j) : hs 17 planeC.p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have t := sep i j ij
  rw [chord] at t
  change hs 17 (coefs planeCS planeCP) _ ≤ _
  rw [hs_serD _ _ 17 rfl,inner_eq_chord hy.2]
  refine (resid_sound (X := 1113877103911668754551067286547922686741510866027480451801560673315252726369306002564920119950530126899082595110740822097336109551117050292542153642510306198303709637294986560078826707091456) (H := 556938551955834377275533643273961343370755433013740225900780336657626363184653001282460059975265063449541297555370411048668054775558525146271076821255153099151854818647493280039413353545728) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) planeCres (chord_pos hy ij) ?_ ?_).le
  · push_cast; linarith
  · simp only [last]; push_cast; linarith [chord_le hy.2 i j]

theorem nC0Good : NodeOK nC0 := by
  apply NodeOK.stripped (ss := [nC0r0, nC0r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC0r0ok, by decide +kernel, nC0r1ok, by decide +kernel⟩

theorem nC1Good : NodeOK nC1 := by
  apply NodeOK.stripped (ss := [nC1r0, nC1r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC1r0ok, by decide +kernel, nC1r1ok, by decide +kernel⟩
theorem nC1step : stepOK nC1 nC0 (519/1000) (7763/1000000) (40982554847809/2^60)
    (6468) 32768 30895 (10237) 32768 30895 = true := by decide +kernel

theorem nC2Good : NodeOK nC2 := by
  apply NodeOK.stripped (ss := [nC2r0, nC2r1, nC2r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC2r0ok, by decide +kernel, nC2r1ok, by decide +kernel, nC2r2ok, by decide +kernel⟩
theorem nC2step : stepOK nC2 nC1 (519/1000) (4493/1000000) (13189306720552/2^60)
    (3464) 32768 31264 (6468) 32768 30895 = true := by decide +kernel

theorem nC3Good : NodeOK nC3 := by
  apply NodeOK.stripped (ss := [nC3r0, nC3r1, nC3r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC3r0ok, by decide +kernel, nC3r1ok, by decide +kernel, nC3r2ok, by decide +kernel⟩
theorem nC3step : stepOK nC3 nC2 (519/1000) (3071/1000000) (6052030854133/2^60)
    (1473) 32768 31482 (3464) 32768 31264 = true := by decide +kernel

theorem nC4Good : NodeOK nC4 := by
  apply NodeOK.stripped (ss := [nC4r0, nC4r1, nC4r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC4r0ok, by decide +kernel, nC4r1ok, by decide +kernel, nC4r2ok, by decide +kernel⟩
theorem nC4step : stepOK nC4 nC3 (519/1000) (1787/1000000) (2017612633062/2^60)
    (1213) 32768 31634 (1473) 32768 31482 = true := by decide +kernel

theorem nC5Good : NodeOK nC5 := by
  apply NodeOK.stripped (ss := [nC5r0, nC5r1, nC5r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC5r0ok, by decide +kernel, nC5r1ok, by decide +kernel, nC5r2ok, by decide +kernel⟩
theorem nC5step : stepOK nC5 nC4 (519/1000) (692/1000000) (499445595796/2^60)
    (546) 32768 31723 (1213) 32768 31634 = true := by decide +kernel

theorem nC6Good : NodeOK nC6 := by
  apply NodeOK.stripped (ss := [nC6r0, nC6r1, nC6r2, nC6r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nC6r0ok, by decide +kernel, nC6r1ok, by decide +kernel, nC6r2ok, by decide +kernel, nC6r3ok, by decide +kernel⟩
theorem nC6step : stepOK nC6 nC5 (519/1000) (894/1000000) (499445595796/2^60)
    (225) 32768 31757 (546) 32768 31723 = true := by decide +kernel

theorem planeCExclude {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U)
    {n : V} (hn : ‖n‖ = 1) {H : ℝ} (top : ∀ i, ⟪n,Y i⟫ ≤ H)
    (a : Fin 3 → Label) (inj : Function.Injective a) (onA : ∀ j, ⟪n,Y (a j)⟫ = H)
    (side : ∀ j, 519/1000 ≤ ‖Y (a j) - Y (a (j+1))‖) (spread : Spread Y a H)
    (lo : ((819 : ℝ) / 981) ≤ H) (hi : H ≤ ((686955 : ℝ) / 812957)) : False := by
  have sp := separation31 hy hu
  have sep : ∀ i j, i ≠ j → 519/1000 ≤ ‖Y i - Y j‖ := by
    intro i j ij
    have := sp i j ij
    rw [chord] at this
    linarith
  have side' : ∀ j, ((519/1000 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    push_cast; exact side
  rcases le_total H ((2300 : ℝ) / 2741) with hi1 | lo1
  · refine step hy hu sep hn a inj top onA side' nC1Good nC0Good planeCGood (planeCMinorant hy.1 sp)
      nC1side nC0side ?_ nC1step lo hi1
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((5141 : ℝ) / 6109) with hi2 | lo2
  · refine step hy hu sep hn a inj top onA side' nC2Good nC1Good planeCGood (planeCMinorant hy.1 sp)
      nC2side nC1side ?_ nC2step lo1 hi2
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((527 : ℝ) / 625) with hi3 | lo3
  · refine step hy hu sep hn a inj top onA side' nC3Good nC2Good planeCGood (planeCMinorant hy.1 sp)
      nC3side nC2side ?_ nC3step lo2 hi3
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((6771 : ℝ) / 8021) with hi4 | lo4
  · refine step hy hu sep hn a inj top onA side' nC4Good nC3Good planeCGood (planeCMinorant hy.1 sp)
      nC4side nC3side ?_ nC4step lo3 hi4
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  rcases le_total H ((4840 : ℝ) / 5731) with hi5 | lo5
  · refine step hy hu sep hn a inj top onA side' nC5Good nC4Good planeCGood (planeCMinorant hy.1 sp)
      nC5side nC4side ?_ nC5step lo4 hi5
    intro X eq
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
      mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
  refine step hy hu sep hn a inj top onA side' nC6Good nC5Good planeCGood (planeCMinorant hy.1 sp)
    nC6side nC5side ?_ nC6step lo5 hi
  intro X eq
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq),
    mul_nonpos_of_nonneg_of_nonpos (by norm_num) (spread X eq)⟩
end T31.Two

-- The local theorem audit includes private lemmas.
