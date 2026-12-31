module
public import T31.TwoStep
public import T31.TwoStripSound
public import T31.Separation31
public import T31.SpreadPlane
public import T31.PlaneA0
public import T31.PlaneA1
public import T31.PlaneA2
public import T31.PlaneA3
public import T31.PlaneA4
public import T31.PlaneA5
public import T31.PlaneA6
public import T31.PlaneA7
public import T31.PlaneA8
public import T31.PlaneA9
public import T31.PlaneA10
public import T31.PlaneA11
public import T31.PlaneA12
public import T31.PlaneA13

@[expose] public section

namespace T31.Two
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def planeA : Series := ⟨planeAS, planeAP, planeAW⟩
theorem planeAGood : planeA.OK := by
  constructor <;> decide +kernel

theorem planeAMinorant {Y : Config} (hy : admissible Y) (sep : Separated Y)
    (i j : Label) (ij : i ≠ j) : hs 17 planeA.p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have t := sep i j ij
  rw [chord] at t
  change hs 17 (coefs planeAS planeAP) _ ≤ _
  rw [hs_serD _ _ 17 rfl,inner_eq_chord hy.2]
  refine (resid_sound (X := 1113877103911668754551067286547922686741510866027480451801560673315252726369306002564920119950530126899082595110740822097336109551117050292542153642510306198303709637294986560078826707091456) (H := 556938551955834377275533643273961343370755433013740225900780336657626363184653001282460059975265063449541297555370411048668054775558525146271076821255153099151854818647493280039413353545728) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) planeAres (chord_pos hy ij) ?_ ?_).le
  · push_cast; linarith
  · simp only [last]; push_cast; linarith [chord_le hy.2 i j]

theorem nA0Good : NodeOK nA0 := by
  apply NodeOK.stripped (ss := [nA0r0, nA0r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA0r0ok, by decide +kernel, nA0r1ok, by decide +kernel⟩

theorem nA1Good : NodeOK nA1 := by
  apply NodeOK.stripped (ss := [nA1r0, nA1r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA1r0ok, by decide +kernel, nA1r1ok, by decide +kernel⟩
theorem nA1step : stepOK nA1 nA0 (850/1000) (5707/1000000) (19461891458516/2^60)
    (4556) 32768 52082 (6747) 32768 52082 = true := by decide +kernel

theorem nA2Good : NodeOK nA2 := by
  apply NodeOK.stripped (ss := [nA2r0, nA2r1, nA2r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA2r0ok, by decide +kernel, nA2r1ok, by decide +kernel, nA2r2ok, by decide +kernel⟩
theorem nA2step : stepOK nA2 nA1 (850/1000) (5887/1000000) (20751549453570/2^60)
    (2643) 32768 52557 (4556) 32768 52082 = true := by decide +kernel

theorem nA3Good : NodeOK nA3 := by
  apply NodeOK.stripped (ss := [nA3r0, nA3r1, nA3r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA3r0ok, by decide +kernel, nA3r1ok, by decide +kernel, nA3r2ok, by decide +kernel⟩
theorem nA3step : stepOK nA3 nA2 (850/1000) (5733/1000000) (19645436562050/2^60)
    (1518) 32768 53058 (2643) 32768 52557 = true := by decide +kernel

theorem nA4Good : NodeOK nA4 := by
  apply NodeOK.stripped (ss := [nA4r0, nA4r1, nA4r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA4r0ok, by decide +kernel, nA4r1ok, by decide +kernel, nA4r2ok, by decide +kernel⟩
theorem nA4step : stepOK nA4 nA3 (850/1000) (3046/1000000) (5365004929538/2^60)
    (1807) 32768 53556 (1518) 32768 53058 = true := by decide +kernel

theorem nA5Good : NodeOK nA5 := by
  apply NodeOK.stripped (ss := [nA5r0, nA5r1, nA5r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA5r0ok, by decide +kernel, nA5r1ok, by decide +kernel, nA5r2ok, by decide +kernel⟩
theorem nA5step : stepOK nA5 nA4 (850/1000) (2851/1000000) (4689623512139/2^60)
    (1542) 32768 53826 (1807) 32768 53556 = true := by decide +kernel

theorem nA6Good : NodeOK nA6 := by
  apply NodeOK.stripped (ss := [nA6r0, nA6r1, nA6r2, nA6r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA6r0ok, by decide +kernel, nA6r1ok, by decide +kernel, nA6r2ok, by decide +kernel, nA6r3ok, by decide +kernel⟩
theorem nA6step : stepOK nA6 nA5 (850/1000) (2692/1000000) (4689623512139/2^60)
    (1345) 32768 54081 (1542) 32768 53826 = true := by decide +kernel

theorem nA7Good : NodeOK nA7 := by
  apply NodeOK.stripped (ss := [nA7r0, nA7r1, nA7r2, nA7r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA7r0ok, by decide +kernel, nA7r1ok, by decide +kernel, nA7r2ok, by decide +kernel, nA7r3ok, by decide +kernel⟩
theorem nA7step : stepOK nA7 nA6 (850/1000) (3103/1000000) (5571377878863/2^60)
    (1823) 32768 54324 (1345) 32768 54081 = true := by decide +kernel

theorem nA8Good : NodeOK nA8 := by
  apply NodeOK.stripped (ss := [nA8r0, nA8r1, nA8r2, nA8r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA8r0ok, by decide +kernel, nA8r1ok, by decide +kernel, nA8r2ok, by decide +kernel, nA8r3ok, by decide +kernel⟩
theorem nA8step : stepOK nA8 nA7 (850/1000) (2729/1000000) (5571377878863/2^60)
    (2832) 32768 54608 (1823) 32768 54324 = true := by decide +kernel

theorem nA9Good : NodeOK nA9 := by
  apply NodeOK.stripped (ss := [nA9r0, nA9r1, nA9r2, nA9r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA9r0ok, by decide +kernel, nA9r1ok, by decide +kernel, nA9r2ok, by decide +kernel, nA9r3ok, by decide +kernel⟩
theorem nA9step : stepOK nA9 nA8 (850/1000) (3165/1000000) (5800348089678/2^60)
    (2343) 32768 54861 (2832) 32768 54608 = true := by decide +kernel

theorem nA10Good : NodeOK nA10 := by
  apply NodeOK.stripped (ss := [nA10r0, nA10r1, nA10r2, nA10r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA10r0ok, by decide +kernel, nA10r1ok, by decide +kernel, nA10r2ok, by decide +kernel, nA10r3ok, by decide +kernel⟩
theorem nA10step : stepOK nA10 nA9 (850/1000) (2727/1000000) (5800348089678/2^60)
    (3361) 32768 55158 (2343) 32768 54861 = true := by decide +kernel

theorem nA11Good : NodeOK nA11 := by
  apply NodeOK.stripped (ss := [nA11r0, nA11r1, nA11r2, nA11r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA11r0ok, by decide +kernel, nA11r1ok, by decide +kernel, nA11r2ok, by decide +kernel, nA11r3ok, by decide +kernel⟩
theorem nA11step : stepOK nA11 nA10 (850/1000) (3187/1000000) (5882781977257/2^60)
    (4526) 32768 55416 (3361) 32768 55158 = true := by decide +kernel

theorem nA12Good : NodeOK nA12 := by
  apply NodeOK.stripped (ss := [nA12r0, nA12r1, nA12r2, nA12r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA12r0ok, by decide +kernel, nA12r1ok, by decide +kernel, nA12r2ok, by decide +kernel, nA12r3ok, by decide +kernel⟩
theorem nA12step : stepOK nA12 nA11 (850/1000) (5886/1000000) (20744286048091/2^60)
    (3760) 32768 55722 (4526) 32768 55416 = true := by decide +kernel

theorem nA13Good : NodeOK nA13 := by
  apply NodeOK.stripped (ss := [nA13r0, nA13r1, nA13r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA13r0ok, by decide +kernel, nA13r1ok, by decide +kernel, nA13r2ok, by decide +kernel⟩
theorem nA13step : stepOK nA13 nA12 (850/1000) (4807/1000000) (13655202300564/2^60)
    (5940) 32768 56297 (3760) 32768 55722 = true := by decide +kernel

theorem planeAExclude {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U)
    {n : V} (hn : ‖n‖ = 1) {H : ℝ} (top : ∀ i, ⟪n,Y i⟫ ≤ H)
    (a : Fin 3 → Label) (inj : Function.Injective a) (onA : ∀ j, ⟪n,Y (a j)⟫ = H)
    (side : ∀ j, 850/1000 ≤ ‖Y (a j) - Y (a (j+1))‖)
    (lo : ((4361 : ℝ) / 5161) ≤ H) (hi : H ≤ ((4940 : ℝ) / 5669)) : False := by
  have sp := separation31 hy hu
  have sep : ∀ i j, i ≠ j → 519/1000 ≤ ‖Y i - Y j‖ := by
    intro i j ij
    have := sp i j ij
    rw [chord] at this
    linarith
  have side' : ∀ j, ((850/1000 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    push_cast; exact side
  rcases le_total H ((16975 : ℝ) / 20017) with hi1 | lo1
  · refine step hy hu sep hn a inj top onA side' nA1Good nA0Good planeAGood (planeAMinorant hy.1 sp)
      nA1side nA0side ?_ nA1step lo hi1
    intro X eq
    norm_num
  rcases le_total H ((2064 : ℝ) / 2425) with hi2 | lo2
  · refine step hy hu sep hn a inj top onA side' nA2Good nA1Good planeAGood (planeAMinorant hy.1 sp)
      nA2side nA1side ?_ nA2step lo1 hi2
    intro X eq
    norm_num
  rcases le_total H ((6195 : ℝ) / 7253) with hi3 | lo3
  · refine step hy hu sep hn a inj top onA side' nA3Good nA2Good planeAGood (planeAMinorant hy.1 sp)
      nA3side nA2side ?_ nA3step lo2 hi3
    intro X eq
    norm_num
  rcases le_total H ((9975 : ℝ) / 11657) with hi4 | lo4
  · refine step hy hu sep hn a inj top onA side' nA4Good nA3Good planeAGood (planeAMinorant hy.1 sp)
      nA4side nA3side ?_ nA4step lo3 hi4
    intro X eq
    norm_num
  rcases le_total H ((6536 : ℝ) / 7625) with hi5 | lo5
  · refine step hy hu sep hn a inj top onA side' nA5Good nA4Good planeAGood (planeAMinorant hy.1 sp)
      nA5side nA4side ?_ nA5step lo4 hi5
    intro X eq
    norm_num
  rcases le_total H ((777 : ℝ) / 905) with hi6 | lo6
  · refine step hy hu sep hn a inj top onA side' nA6Good nA5Good planeAGood (planeAMinorant hy.1 sp)
      nA6side nA5side ?_ nA6step lo5 hi6
    intro X eq
    norm_num
  rcases le_total H ((3555 : ℝ) / 4133) with hi7 | lo7
  · refine step hy hu sep hn a inj top onA side' nA7Good nA6Good planeAGood (planeAMinorant hy.1 sp)
      nA7side nA6side ?_ nA7step lo6 hi7
    intro X eq
    norm_num
  rcases le_total H ((5656 : ℝ) / 6565) with hi8 | lo8
  · refine step hy hu sep hn a inj top onA side' nA8Good nA7Good planeAGood (planeAMinorant hy.1 sp)
      nA8side nA7side ?_ nA8step lo7 hi8
    intro X eq
    norm_num
  rcases le_total H ((5304 : ℝ) / 6145) with hi9 | lo9
  · refine step hy hu sep hn a inj top onA side' nA9Good nA8Good planeAGood (planeAMinorant hy.1 sp)
      nA9side nA8side ?_ nA9step lo8 hi9
    intro X eq
    norm_num
  rcases le_total H ((6132 : ℝ) / 7093) with hi10 | lo10
  · refine step hy hu sep hn a inj top onA side' nA10Good nA9Good planeAGood (planeAMinorant hy.1 sp)
      nA10side nA9side ?_ nA10step lo9 hi10
    intro X eq
    norm_num
  rcases le_total H ((2911 : ℝ) / 3361) with hi11 | lo11
  · refine step hy hu sep hn a inj top onA side' nA11Good nA10Good planeAGood (planeAMinorant hy.1 sp)
      nA11side nA10side ?_ nA11step lo10 hi11
    intro X eq
    norm_num
  rcases le_total H ((1075 : ℝ) / 1237) with hi12 | lo12
  · refine step hy hu sep hn a inj top onA side' nA12Good nA11Good planeAGood (planeAMinorant hy.1 sp)
      nA12side nA11side ?_ nA12step lo11 hi12
    intro X eq
    norm_num
  refine step hy hu sep hn a inj top onA side' nA13Good nA12Good planeAGood (planeAMinorant hy.1 sp)
    nA13side nA12side ?_ nA13step lo12 hi
  intro X eq
  norm_num
end T31.Two

-- The local theorem audit includes private lemmas.
