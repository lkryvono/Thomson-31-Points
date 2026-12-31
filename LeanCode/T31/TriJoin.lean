module
public import T31.TriAngles

@[expose] public section
namespace T31.Fan
open Two Finset CaseGeometry CaseGeometry.Faceted
open scoped RealInnerProductSpace
set_option maxHeartbeats 2500000
theorem noThree_of {D : TriData} (C : D.Cert) {Y : Config} (hy : admissible Y)
    (hu : energy Y ≤ U) (b : Bounds31 Y) (A : Faceted Y) : A.NoThree := by
  intro l deg
  obtain ⟨i,j,k,nbr,t1,t2,t3⟩ := three_tiles A hy b.cap l deg
  obtain ⟨x,y,z,x0,y0,z0,e⟩ := star_inside A hy b.cap t1 t2 t3
  obtain ⟨li,lj,ij⟩ := tile_ne A t1
  obtain ⟨_,lk,jk⟩ := tile_ne A t2
  have ki := (tile_ne A t3).2.2
  have far : ∀ a, l ≠ a → a ≠ i → a ≠ j → a ≠ k → 0.853 ≤ chord Y l a := by
    intro a la ai aj ak
    by_contra! h
    obtain ⟨n,d,q,r,f⟩ := b.exposed _ _ la h.le
    have := (edge_of_exposed hy A (by norm_num) b.cap la q r f).member
    simp [nbr,ai,aj,ak] at this
  have un := hy.2
  obtain ⟨n1,s1,u1,h1,on1,m1⟩ := A.tile_plane b.cap t1
  have o1 := on1 l (by simp)
  have fi : 0.519 ≤ ‖Y l - Y i‖ := (b.sep l i li).le
  have ri : ‖Y l - Y i‖ ≤ 1.063 :=
    (b.longest _ _ ⟨u1,m1⟩ _ _ o1 (on1 i (by simp))).le.trans (by norm_num)
  obtain ⟨n2,s2,u2,h2,on2,m2⟩ := A.tile_plane b.cap t2
  have o2 := on2 l (by simp)
  have fj : 0.519 ≤ ‖Y l - Y j‖ := (b.sep l j lj).le
  have rj : ‖Y l - Y j‖ ≤ 1.063 :=
    (b.longest _ _ ⟨u2,m2⟩ _ _ o2 (on2 j (by simp))).le.trans (by norm_num)
  obtain ⟨n3,s3,u3,h3,on3,m3⟩ := A.tile_plane b.cap t3
  have o3 := on3 l (by simp)
  have fk : 0.519 ≤ ‖Y l - Y k‖ := (b.sep l k lk).le
  have rk : ‖Y l - Y k‖ ≤ 1.063 :=
    (b.longest _ _ ⟨u3,m3⟩ _ _ o3 (on3 k (by simp))).le.trans (by norm_num)
  have I1i := at_side (un l) (un i) u1 fi ri h1.le o1 (on1 i (by simp))
  have I1j := at_side (un l) (un j) u1 fj rj h1.le o1 (on1 j (by simp))
  have I2j := at_side (un l) (un j) u2 fj rj h2.le o2 (on2 j (by simp))
  have I2k := at_side (un l) (un k) u2 fk rk h2.le o2 (on2 k (by simp))
  have I3k := at_side (un l) (un k) u3 fk rk h3.le o3 (on3 k (by simp))
  have I3i := at_side (un l) (un i) u3 fi ri h3.le o3 (on3 i (by simp))
  have dep := hat_dependent (un l) (un i) (un j) (un k) I1i.1 I1j.1 I2k.1 e
  have pi := mul_pos x0 (perp_pos (un l) (un i) I1i.1)
  have pj := mul_pos y0 (perp_pos (un l) (un j) I1j.1)
  have pk := mul_pos z0 (perp_pos (un l) (un k) I2k.1)
  have hi := hat_norm (un l) (un i) I1i.1
  have hj := hat_norm (un l) (un j) I1j.1
  have hk := hat_norm (un l) (un k) I2k.1
  have g1 := hat_norm (un l) u1 I1i.2.1
  have g2 := hat_norm (un l) u2 I2j.2.1
  have g3 := hat_norm (un l) u3 I3k.2.1
  have six := six_le hi hj hk g1 g2 g3 pi pj pk dep
  have dep2 : (y * ‖perp (Y l) (Y j)‖) • hat (Y l) (Y j) + (z * ‖perp (Y l) (Y k)‖) • hat (Y l) (Y k) +
      (x * ‖perp (Y l) (Y i)‖) • hat (Y l) (Y i) = 0 := by rw [← dep]; abel
  have dep3 : (z * ‖perp (Y l) (Y k)‖) • hat (Y l) (Y k) + (x * ‖perp (Y l) (Y i)‖) • hat (Y l) (Y i) +
      (y * ‖perp (Y l) (Y j)‖) • hat (Y l) (Y j) = 0 := by rw [← dep]; abel
  obtain ⟨b1,k12⟩ := apart31 hi hj hk g1 g2 g3 pi pj pk dep
    I1i.2.2.2.1 I1j.2.2.2.1 I2j.2.2.2.1 I2k.2.2.2.1 I3k.2.2.2.1 I3i.2.2.2.1
    I1i.2.2.2.2 I1j.2.2.2.2
  obtain ⟨b2,k23⟩ := apart31 hj hk hi g2 g3 g1 pj pk pi dep2
    I2j.2.2.2.1 I2k.2.2.2.1 I3k.2.2.2.1 I3i.2.2.2.1 I1i.2.2.2.1 I1j.2.2.2.1
    I2j.2.2.2.2 I2k.2.2.2.2
  obtain ⟨b3,k31⟩ := apart31 hk hi hj g3 g1 g2 pk pi pj dep3
    I3k.2.2.2.1 I3i.2.2.2.1 I1i.2.2.2.1 I1j.2.2.2.1 I2j.2.2.2.1 I2k.2.2.2.1
    I3k.2.2.2.2 I3i.2.2.2.2
  obtain ⟨lo1,hi1⟩ := normal_range (un l) u1 u2 o1 o2 h1.le b1 h2.le b2 k12
  have cr1 := C.cross _ _ _ h1.le b1 h2.le b2 lo1 hi1
  obtain ⟨lo2,hi2⟩ := normal_range (un l) u2 u3 o2 o3 h2.le b2 h3.le b3 k23
  have cr2 := C.cross _ _ _ h2.le b2 h3.le b3 lo2 hi2
  obtain ⟨lo3,hi3⟩ := normal_range (un l) u3 u1 o3 o1 h3.le b3 h1.le b1 k31
  have cr3 := C.cross _ _ _ h3.le b3 h1.le b1 lo3 hi3
  have E := energy_bound C hy b.sep far li lj lk ij jk ki u1 u2 u3 h1.le b1 h2.le b2 h3.le b3 m1 m2 m3
  rw [real_inner_comm n1 (Y l),real_inner_comm n2 (Y l),real_inner_comm n3 (Y l),o1,o2,o3] at E
  have ang := mul_le_mul_of_nonneg_left six C.c0
  rw [I1i.2.2.1,I1j.2.2.1,I2j.2.2.1,I2k.2.2.1,I3k.2.2.1,I3i.2.2.1] at ang
  have F1i := C.inc _ _ h1.le b1 fi ri
  rw [← inner_eq_chord un] at F1i
  have F1j := C.inc _ _ h1.le b1 fj rj
  rw [← inner_eq_chord un] at F1j
  have F2j := C.inc _ _ h2.le b2 fj rj
  rw [← inner_eq_chord un] at F2j
  have F2k := C.inc _ _ h2.le b2 fk rk
  rw [← inner_eq_chord un] at F2k
  have F3k := C.inc _ _ h3.le b3 fk rk
  rw [← inner_eq_chord un] at F3k
  have F3i := C.inc _ _ h3.le b3 fi ri
  rw [← inner_eq_chord un] at F3i
  linarith only [F1i,F1j,F2j,F2k,F3k,F3i,ang,E,hu,cr1,cr2,cr3]
end T31.Fan

-- The local theorem audit includes private lemmas.
