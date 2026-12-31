module
public import T31.SepStep
public import T31.SepBase
public import T31.Crossing
public import T31.Sep478
public import T31.Sep505
public import T31.Sep515
public import T31.Sep518
public import T31.Sep519

@[expose] public section

namespace T31.Two
set_option maxHeartbeats 1500000
theorem separation31 {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) : Separated Y := by
  have g400 : Beyond Y 400 := by
    intro i j ij
    have h : 0.400 < ‖Y i - Y j‖ := lt_of_not_ge fun le => (not_lt.mpr hu) (short_energy hy.1 ij le)
    push_cast; linarith
  have g478 : Beyond Y 478 := by
    refine sepStep hy hu g400 (G := s478grid) s478_res s478_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s478_m0
    · exact s478_m1
    · exact s478_m2
    · exact s478_m3
    · exact s478_m4
  have g505 : Beyond Y 505 := by
    refine sepStep hy hu g478 (G := s505grid) s505_res s505_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s505_m0
    · exact s505_m1
    · exact s505_m2
    · exact s505_m3
    · exact s505_m4
  have g515 : Beyond Y 515 := by
    refine sepStep hy hu g505 (G := s515grid) s515_res s515_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s515_m0
    · exact s515_m1
    · exact s515_m2
    · exact s515_m3
    · exact s515_m4
  have g518 : Beyond Y 518 := by
    refine sepStep hy hu g515 (G := s518grid) s518_res s518_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s518_m0
    · exact s518_m1
    · exact s518_m2
    · exact s518_m3
    · exact s518_m4
  have g519 : Beyond Y 519 := by
    refine sepStep hy hu g518 (G := s519grid) s519_res s519_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s519_m0
    · exact s519_m1
    · exact s519_m2
    · exact s519_m3
    · exact s519_m4
  intro i j ij
  have h := g519 i j ij
  push_cast at h
  unfold chord
  linarith
end T31.Two

-- The local theorem audit includes private lemmas.
