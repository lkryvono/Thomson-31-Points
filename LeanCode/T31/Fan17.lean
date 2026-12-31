module
public import T31.Fold17

@[expose] public section
set_option maxRecDepth 8192
namespace T31.FP.Fold
open CaseGeometry Face P16 Finset Rims Lanes
noncomputable section

variable {Y : Config} {A : Faceted Y} {f : Fold} {L : Label → ℕ} {i j k : Label}
theorem at_face (g : Ready31 A) (b : Bounds31 Y) (h : f.Valid) (l : ∀ i, L i<6)
    (t : A.atlas.Tri j i k) (s : {i,j,k} ∈ A.tiles) :
    (f.value A L i j k:ℝ) ≤ S*f.p.tileValue A {i,j,k} +
      charge A (f.incline A L) {i,j,k} + charge A (f.flux A L) {i,j,k} + f.add := by
  have u := h.faces (opposite A L i j k) (opposite A L j k i) (opposite A L k i j)
    (code_lt l) (code_lt l) (code_lt l) _ _ _ (Labels.tile_domain g.geo b s)
  rw [at_side g f l t,at_side g f l t.rot.rot,at_side g f l t.rot] at u
  rw [value,Int.cast_add,Labels.physical_F f.p s,Price.F,at_charge g _ t s,at_charge g _ t s]
  linarith only [u]

theorem cancel_flux (g : Ready31 A) (h : f.Valid) (l : ∀ i, L i<6) :
    total A (f.flux A L) = 0 := by
  apply cancel g
  intro i j _
  unfold flux
  rw [h.transfer _ (l _) _ (l _),Labels.rev Y i j]

theorem cancel_angles (g : Ready31 A) (h : f.Valid) (l : ∀ i, L i<6) :
    (∑ i, (f.Q (L i):ℝ)) + total A (f.incline A L) ≤ 0 := by
  have z := Words.sum_tilt g (fun i => (f.W (L i):ℝ))
  rw [show total A (f.incline A L) = _ from z,sum_mul,← sum_add_distrib]
  exact sum_nonpos (fun i _ => Q_bound h (l i))

/-- The oriented fee may have any decomposition, including signed
exchanges between the two opposite tags. No minimization over tags here. -/
theorem fan (g : Ready31 A) (b : Bounds31 Y) (h : f.Valid) (l : ∀ i, L i<6)
    (r : Fee) (local_le : ∀ i j k, A.atlas.Tri j i k → {i,j,k} ∈ A.tiles →
      r i j + r j k + r k i ≤ f.value A L i j k) :
    (∑ i, (f.Q (L i):ℝ)) + total A r ≤ S*(energy Y-V) := by
  have one (s) (hs : s ∈ A.tiles) :
      charge A r s ≤ S*f.p.tileValue A s + charge A (f.incline A L) s +
        charge A (f.flux A L) s + f.add := by
    obtain ⟨i,j,k,t,rfl⟩ := Plane.order_face g hs
    rw [at_charge g _ t hs]
    exact (local_le i j k t hs).trans (at_face g b h l t hs)
  have z := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,charge_sum g,charge_sum g,charge_sum g,
    cancel_flux g h l,← mul_sum,sum_const,g.tiles,nsmul_eq_mul] at z
  push_cast at z
  have pay := mul_le_mul_of_nonneg_left (f.p.hull_bound A g.geo h.price) P16.pos.le
  linarith only [pay,z,h.baseline,cancel_angles g h l]
end
end T31.FP.Fold
