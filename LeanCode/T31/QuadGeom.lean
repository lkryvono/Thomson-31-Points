module
public import T31.Corners
public import T31.QuadBands

@[expose] public section
noncomputable section
namespace T31.Quad
open Finset Face CaseGeometry CaseGeometry.Faceted Corners
open scoped RealInnerProductSpace
set_option maxHeartbeats 600000
variable {Y : Config} {A : Faceted Y} {i j k : Label}
theorem chord_rev (Y : Config) (i j : Label) : chord Y i j = chord Y j i := norm_sub_rev _ _
theorem dot_chord (hy : admissible Y) (i j : Label) :
    dot (chord Y i j) = ⟪Y i, Y j⟫ := by rw [dot,chord_sq hy.2];ring
theorem angular (hy : admissible Y) (i j k : Label) :
    α (chord Y j k) (chord Y k i) (chord Y i j) = ang Y i j k := by
  rw [chord_rev Y k i,α,angle_swap,dot_chord hy,dot_chord hy,dot_chord hy];rfl
theorem in_range (g : Geometry A) (e : A.Edge i j) : Range (chord Y i j) :=
  ⟨(g.sep _ _ e.ne).le,(g.short _ _ e).le⟩
theorem cap_from_support {x y z : ℝ} (hh : 0 ≤ supportPoly (dot x) (dot y) (dot z) 0.845) :
    0 ≤ cap (rd qp.p) x y z := by
  unfold supportPoly dot at hh
  unfold cap
  norm_num [rd,qp,scale] at *
  linarith only [hh,sq_nonneg (x*y*z)]
theorem feasible (g : Geometry A) (ht : {i,j,k} ∈ A.tiles) :
    Feasible (chord Y j k) (chord Y k i) (chord Y i j) := by
  refine ⟨in_range g (on_edge'' ht),in_range g (on_edge' ht).rev,in_range g (on_edge ht),?_⟩
  apply cap_from_support
  rw [chord_rev Y k i,dot_chord g.admiss,dot_chord g.admiss,dot_chord g.admiss]
  obtain ⟨n,d,hn,lo,on,_⟩ := A.tile_plane g.cap ht
  exact PhysicalFace.support_from_plane _ _ _ _ hn (g.admiss.2 i) (g.admiss.2 j)
    (g.admiss.2 k) (g.admiss.1.ne (tile_ne A ht).1) (on i (by simp)) (on j (by simp))
    (on k (by simp)) (by norm_num) lo.le (by norm_num)
theorem flip_feasible {x y z : ℝ} (h : Feasible x y z) : Feasible y x z := by
  exact ⟨h.2.1,h.1,h.2.2.1,by rw [show cap (rd qp.p) y x z = cap (rd qp.p) x y z by unfold cap; ring];exact h.2.2.2⟩
theorem rot_feasible {x y z : ℝ} (h : Feasible x y z) : Feasible y z x := by
  exact ⟨h.2.1,h.2.2.1,h.1,by rw [cap_rot];exact h.2.2.2⟩
theorem part_sym (i : Style) (x y z : ℝ) : part i x z y = part i x y z := by
  unfold part score α
  rw [angle_swap]
  ring
theorem flip_total {d : Kind} (e : d.i = d.j) (x y z : ℝ) : total d y x z = total d x y z := by
  unfold total
  rw [e,part_sym d.j y z x,part_sym d.j x y z,part_sym d.k z y x]
  ring
theorem rot_total (x y z : ℝ) : total kind2 y z x = total kind2 x y z := by
  unfold total kind2;ring

theorem lower2 (H : Proof) {d : Kind} (hd : Covered d) (eq : d.i = d.j) (e : d.bc = false)
    {x y z : ℝ} (h : Feasible x y z) : rd d.L ≤ total d x y z := by
  rcases le_total x y with q|q
  · exact apply_bands H hd h ⟨fun _ => q,by simp [e]⟩
  · rw [← flip_total eq]
    exact apply_bands H hd (flip_feasible h) ⟨fun _ => q,by simp [e]⟩
theorem lower3 (H : Proof) {x y z : ℝ} (h : Feasible x y z) : rd kind2.L ≤ total kind2 x y z := by
  have two {x y z : ℝ} (h : Feasible x y z) (xz : x ≤ z) (yz : y ≤ z) :
      rd kind2.L ≤ total kind2 x y z := by
    rcases le_total x y with q|q
    · exact apply_bands H H.plain h ⟨fun _ => q,fun _ => yz⟩
    · rw [← flip_total (d:=kind2) rfl]
      exact apply_bands H H.plain (flip_feasible h) ⟨fun _ => q,fun _ => xz⟩
  rcases (show (x ≤ z ∧ y ≤ z) ∨ (y ≤ x ∧ z ≤ x) ∨ (z ≤ y ∧ x ≤ y) by
    rcases le_total x y with p|p
    · rcases le_total y z with q|q
      · exact .inl ⟨p.trans q,q⟩
      · exact .inr (.inr ⟨q,p⟩)
    · rcases le_total x z with q|q
      · exact .inl ⟨q,p.trans q⟩
      · exact .inr (.inl ⟨p,q⟩)) with d|d|d
  · exact two h d.1 d.2
  · rw [← rot_total];exact two (rot_feasible h) d.1 d.2
  · rw [rot_total z x y];exact two (rot_feasible (rot_feasible h)) d.1 d.2
end T31.Quad

-- The local theorem audit includes private lemmas.
