module
public import T31.TwoExposure
public import T31.ExposureBasic
public import T31.ExposureCase0
public import T31.ExposureCase1
public import T31.ExposureCase2
public import T31.ExposureCase3
public import T31.ExposureCase4
public import T31.ExposureCase5
public import T31.ExposureCase6
public import T31.ExposureCase7
public import T31.ExposureCase8
public import T31.ExposureCase9
public import T31.ExposureCase10
public import T31.ExposureCase11
public import T31.ExposureCase12
public import T31.ExposureCase13
public import T31.ExposureCase14
public import T31.ExposureCase15

@[expose] public section
namespace T31.Two
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem exposureCert : four31.Cert where
  toGood := good_of four_base
  free := four_free
  pairs := four_pair
  total := four_total
  ends := by decide +kernel
  side1 := by
    intro c hc
    change c ∈ [ec0,ec1,ec2,ec3,ec4,ec5,ec6,ec7,ec8,ec9,ec10,ec11,ec12,ec13,ec14,ec15] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact four_side10
    · exact four_side11
    · exact four_side12
    · exact four_side13
    · exact four_side14
    · exact four_side15
    · exact four_side16
    · exact four_side17
    · exact four_side18
    · exact four_side19
    · exact four_side110
    · exact four_side111
    · exact four_side112
    · exact four_side113
    · exact four_side114
    · exact four_side115
  side2 := by
    intro c hc
    change c ∈ [ec0,ec1,ec2,ec3,ec4,ec5,ec6,ec7,ec8,ec9,ec10,ec11,ec12,ec13,ec14,ec15] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact four_side20
    · exact four_side21
    · exact four_side22
    · exact four_side23
    · exact four_side24
    · exact four_side25
    · exact four_side26
    · exact four_side27
    · exact four_side28
    · exact four_side29
    · exact four_side210
    · exact four_side211
    · exact four_side212
    · exact four_side213
    · exact four_side214
    · exact four_side215
  cross := by
    intro c hc
    change c ∈ [ec0,ec1,ec2,ec3,ec4,ec5,ec6,ec7,ec8,ec9,ec10,ec11,ec12,ec13,ec14,ec15] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact four_cross0
    · exact four_cross1
    · exact four_cross2
    · exact four_cross3
    · exact four_cross4
    · exact four_cross5
    · exact four_cross6
    · exact four_cross7
    · exact four_cross8
    · exact four_cross9
    · exact four_cross10
    · exact four_cross11
    · exact four_cross12
    · exact four_cross13
    · exact four_cross14
    · exact four_cross15

open T31.CaseGeometry
open scoped RealInnerProductSpace
theorem exposure31 {Y : Config} (hY : minimizes Y) (hU : energy Y ≤ U)
    (i j : Label) (ij : i ≠ j) (hd : chord Y i j ≤ 0.853) :
    ∃ (m : V) (d : ℝ), ⟪m,Y i⟫ = d ∧ ⟪m,Y j⟫ = d ∧
      ∀ z, z ≠ i → z ≠ j → ⟪m,Y z⟫ < d :=
  expose31_of_cert exposureCert hY hU i j ij hd

end T31.Two

-- The local theorem audit includes private lemmas.
