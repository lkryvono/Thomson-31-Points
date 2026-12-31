module
public import T31.Crossing
public import T31.HullCliqueTile

@[expose] public section

/-! P5. Determinants of the boundary triangle and of individual tiles.
The lower bound uses the plane identity, separation and support only.
No assumptions on the degrees, faciality or the search. -/
namespace T31.Disk
open CaseGeometry Finset
open scoped RealInnerProductSpace
noncomputable section

def D (x y z : ℝ) :=
  (2*x*y+2*y*z+2*z*x-x^2-y^2-z^2-x*y*z)/4

private theorem inc {x y z : ℝ} (hx : 0.269 ≤ x) (hy : 0.269 ≤ y)
    (xz : x ≤ z) (hz : z ≤ 0.8) : D 0.269 y z ≤ D x y z := by
  have p : 0 ≤ 2*y+2*z-x-0.269-y*z := by
    nlinarith only [xz,hx,hy,mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ 2-z by linarith)]
  unfold D
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) p]

private theorem lower_aux {x y z : ℝ} (hx : 0.269 ≤ x) (hy : 0.269 ≤ y)
    (hz : 0.269 ≤ z) (xz : x ≤ z) (yz : y ≤ z)
    (h : 4*(1-0.845^2)*D x y z ≥ 0.845^2*x*y*z) : 0.187^2 < D x y z := by
  rcases le_total z 0.8 with sm|lg
  · have a := inc hx hy xz sm
    have b := inc hy (le_refl 0.269) yz sm
    rw [show D y 0.269 z = D 0.269 y z by unfold D; ring] at b
    refine lt_of_lt_of_le ?_ (b.trans a)
    unfold D
    nlinarith only [sm,hz,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr sm)]
  · have s := mul_le_mul hx hy (by norm_num) (by linarith)
    have t := mul_le_mul s lg (by norm_num) (by linarith)
    linarith only [t,h]

theorem lower {x y z : ℝ} (hx : 0.269 ≤ x) (hy : 0.269 ≤ y) (hz : 0.269 ≤ z)
    (h : 4*(1-0.845^2)*D x y z ≥ 0.845^2*x*y*z) : 0.187^2 < D x y z := by
  rcases le_total x z with xz|zx
  · rcases le_total y z with yz|zy
    · exact lower_aux hx hy hz xz yz h
    · rw [show D x y z = D z x y by unfold D;ring] at h ⊢
      exact lower_aux hz hx hy zy (xz.trans zy) (by linarith)
  · rcases le_total y x with yx|xy
    · rw [show D x y z = D y z x by unfold D;ring] at h ⊢
      exact lower_aux hy hz hx yx zx (by linarith)
    · rw [show D x y z = D z x y by unfold D;ring] at h ⊢
      exact lower_aux hz hx hy (zx.trans xy) xy (by linarith)

theorem upper {x y z : ℝ} (hx : 0.428 ≤ x) (hy : 0.428 ≤ y) (hz : 0.428 ≤ z)
    (h : z ≤ 1) : 1-x^2-y^2-z^2+2*x*y*z < 0.781^2 := by
  have xy := mul_le_mul hx hy (by norm_num) (by linarith)
  nlinarith only [hz,sq_nonneg (x-y),sq_nonneg (z-0.428),
    mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr h)]

variable {Y : Config} (A : Faceted Y) {i j k : Label}

theorem dot_le (hy : admissible Y) (cap : Cap Y 0.845) (e : A.Edge i j) :
    0.428 ≤ ⟪Y i,Y j⟫ := by
  obtain ⟨n,s,hn,hs,a,b,_⟩ := A.edge_support cap e
  have l := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num : (0:ℝ)≤0.845)
    (hs.trans_eq a.symm) (hs.trans_eq b.symm)
  linarith only [l]

theorem det_lt (hy : admissible Y) (cap : Cap Y 0.845) (cy : triangle A.mask i j k) :
    |sideMap (Y i) (Y j) (Y k)| < 0.781 := by
  have h := upper (dot_le A hy cap cy.2.2.2.1)
    (dot_le A hy cap (i:=i) (j:=k) ((A.mask_sym ..).trans cy.2.2.2.2.2))
    (dot_le A hy cap cy.2.2.2.2.1) (exposed_by_label hy cy.2.1).le
  change |PhysicalFace.oriented _ _ _| < _
  have s := PhysicalFace.oriented_sq _ _ _ (hy.2 i) (hy.2 j) (hy.2 k)
  nlinarith only [s,h,sq_abs (PhysicalFace.oriented (Y i) (Y j) (Y k)),
    abs_nonneg (PhysicalFace.oriented (Y i) (Y j) (Y k))]

theorem support_chords (hy : admissible Y) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (cap : Cap Y a) (t : {i,j,k} ∈ A.tiles) :
    let x := chord Y i j ^ 2
    let y := chord Y i k ^ 2
    let z := chord Y j k ^ 2
    4*(1-a^2)*D x y z ≥ a^2*x*y*z := by
  obtain ⟨n,s,hn,hs,on,_⟩ := A.tile_plane cap t
  have u := PhysicalFace.support_from_plane n (Y i) (Y j) (Y k) hn (hy.2 i) (hy.2 j) (hy.2 k)
    (hy.1.ne (tile_ne A t).1) (on i (by simp)) (on j (by simp)) (on k (by simp)) ha hs.le ha'
  have p : 0 < 1-a^2 := by nlinarith
  unfold supportPoly at u
  field_simp at u
  dsimp only [D]
  rw [chord_sq hy.2,chord_sq hy.2,chord_sq hy.2]
  linarith only [u]

theorem det_gt (hy : admissible Y) (cap : Cap Y 0.845) (sep : Separated Y)
    (t : {i,j,k} ∈ A.tiles) : 0.187 < |sideMap (Y i) (Y j) (Y k)| := by
  obtain ⟨ij,ik,jk⟩ := tile_ne A t
  have low {x y} (h : x ≠ y) : 0.269 ≤ chord Y x y ^ 2 := by nlinarith [sep x y h]
  have h := lower (low ij) (low ik) (low jk) (support_chords A hy (by norm_num) (by norm_num) cap t)
  unfold D at h
  rw [chord_sq hy.2,chord_sq hy.2,chord_sq hy.2] at h
  change 0.187 < |PhysicalFace.oriented _ _ _|
  have s := PhysicalFace.oriented_sq _ _ _ (hy.2 i) (hy.2 j) (hy.2 k)
  nlinarith only [s,h,sq_abs (PhysicalFace.oriented (Y i) (Y j) (Y k)),
    abs_nonneg (PhysicalFace.oriented (Y i) (Y j) (Y k))]
end
end T31.Disk

-- The local theorem audit includes private lemmas.
