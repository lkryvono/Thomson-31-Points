module
public import T31.QuadTotal

@[expose] public section
noncomputable section
namespace T31.Quad
open Finset Face CaseGeometry CaseGeometry.Faceted Corners
variable {Y : Config} {A : Faceted Y} {i j : Label} (R : A.FourRing i j)
def spoke (Y : Config) (x y : Label) := (pick (chord Y x y)).spokeT.val (chord Y x y)
def transfer (Y : Config) (x y : Label) := (pick (chord Y x y)).rimT.val (chord Y x y)
def inc (x y z : Label) := pay Y (coeff i j) (wt R) x y z
theorem part_at (hy : admissible Y) {s : Style} {x y z : Label}
    (hamt : rd qp.q + rd (bounds (chord Y y z) s).extra = coeff i j x)
    (ht : (bounds (chord Y y z) s).turn.val (chord Y y z) = wt R y z) :
    part s (chord Y y z) (chord Y z x) (chord Y x y) =
      inc R x y z + (bounds (chord Y y z) s).credit.val (chord Y y z) := by
  rw [part,score,hamt,ht,angular hy,inc,pay,corner,chord_rev Y y x]
  ring

@[simp] theorem aff_zero (x : ℝ) : zeroAff.val x = 0 := by simp [zeroAff,Aff.val,rd]
@[simp] theorem aff_neg (a : Aff) (x : ℝ) : (negAff a).val x = -a.val x := by
  simp [negAff,Aff.val];ring
@[simp] theorem rd_zero : rd 0 = 0 := by simp [rd]

theorem shared_side (hy : admissible Y) {x y z : Label} (mx : mark i j x) (my : mark i j y ∨ mark i j z) :
    part .shared (chord Y y z) (chord Y z x) (chord Y x y) =
      inc R x y z - spoke Y y z := by
  rw [part_at R hy (by simp [bounds,style,coeff,mx]) (by simp [bounds,style,wt,my])]
  simp [bounds,style,spoke,sub_eq_add_neg]
theorem free_side (hy : admissible Y) {x y z : Label} (mx : ¬ mark i j x) (my : mark i j y ∨ mark i j z) :
    part .free (chord Y y z) (chord Y z x) (chord Y x y) = inc R x y z := by
  rw [part_at R hy (by simp [bounds,style,coeff,mx]) (by simp [bounds,style,wt,my])]
  simp [bounds,style]

theorem flank_side (hy : admissible Y) {x y z : Label} (mx : ¬ mark i j x) (my : mark i j y ∨ mark i j z) :
    part .flank (chord Y y z) (chord Y z x) (chord Y x y) = inc R x y z + spoke Y y z := by
  rw [part_at R hy (by simp [bounds,style,coeff,mx]) (by simp [bounds,style,wt,my])]
  rfl
theorem seam_side (hy : admissible Y) {x y z : Label} (mx : mark i j x)
    (my : ¬ mark i j y) (mz : ¬ mark i j z) (he : rimEdge R y z) :
    part .seam (chord Y y z) (chord Y z x) (chord Y x y) = inc R x y z - transfer Y y z := by
  rw [part_at R hy (by simp [bounds,style,coeff,mx]) (by simp [bounds,style,wt,my,mz,he])]
  simp [bounds,style,transfer,sub_eq_add_neg]
theorem back_side (hy : admissible Y) {x y z : Label} (mx : ¬ mark i j x)
    (my : ¬ mark i j y) (mz : ¬ mark i j z) (he : rimEdge R y z) :
    part .back (chord Y y z) (chord Y z x) (chord Y x y) = inc R x y z + transfer Y y z := by
  rw [part_at R hy (by simp [bounds,style,coeff,mx]) (by simp [bounds,style,wt,my,mz,he])]
  rfl
theorem outer_side (hy : admissible Y) {x y z : Label} (mx : ¬ mark i j x)
    (my : ¬ mark i j y) (mz : ¬ mark i j z) (he : ¬ rimEdge R y z) :
    part .outer (chord Y y z) (chord Y z x) (chord Y x y) = inc R x y z := by
  rw [part_at R hy (by simp [bounds,style,coeff,mx]) (by simp [bounds,style,wt,my,mz,he])]
  simp [bounds,style]

theorem cent (H : Proof) (g : Geometry A) {x : Label} (ht : {i,j,x} ∈ A.tiles) :
    rd kind0.L + spoke Y x i + spoke Y x j ≤ billR R {i,j,x} := by
  have n : ¬ mark i j x := not_or.mpr ⟨(tile_ne A ht).2.1.symm,(tile_ne A ht).2.2.symm⟩
  have a : mark i j i := .inl rfl
  have b : mark i j j := .inr rfl
  have h := lower2 H H.core rfl rfl (feasible g ht)
  simp only [total,kind0] at h; rw [show part .central = part .free from rfl] at h
  rw [shared_side R g.admiss a (.inl b),shared_side R g.admiss b (.inr a),free_side R g.admiss n (.inl a),
    show spoke Y j x = spoke Y x j by unfold spoke;rw [chord_rev Y j x]] at h
  rw [bill_tile R ht]
  unfold inc at h
  simp only [kind0]
  linarith

theorem front (H : Proof) (g : Geometry A) {x y : Label} (hr : (x,y) ∈ R.rim) :
    rd kind1.L - spoke Y x (R.tip y) + transfer Y x y ≤ billR R (R.front (x,y)) := by
  have ht : {x,y,R.tip y} ∈ A.tiles := R.front_tile g.facial hr
  have mx : ¬ mark i j x := by
    rcases ((R.mem_rim _).mp hr).1 with u|u <;> change x = _ at u <;> rw [u] <;>
      simp [mark,R.ik.ne.symm,R.il.ne.symm,R.jk.ne.symm,R.jl.ne.symm]
  have my : ¬ mark i j y := by
    rcases ((R.mem_rim _).mp hr).2 with u|u <;> change y = _ at u <;> rw [u] <;>
      simp [mark,R.iu.ne.symm,R.iv.symm,R.ju.symm,R.jv.ne.symm]
  have mz : mark i j (R.tip y) := by unfold FourRing.tip;split <;> simp [mark]
  have h := apply_bands H H.border (feasible g ht) (by simp [order,kind1])
  simp only [total,kind1] at h
  rw [free_side R g.admiss mx (.inr mz),flank_side R g.admiss my (.inl mz),seam_side R g.admiss mz mx my (.inl hr),
    show spoke Y (R.tip y) x = spoke Y x (R.tip y) by unfold spoke;rw [chord_rev Y (R.tip y) x]] at h
  change _ ≤ billR R {x,y,R.tip y}
  rw [bill_tile R ht]
  unfold inc at h
  simp only [kind1]
  linarith
end T31.Quad

-- The local theorem audit includes private lemmas.
