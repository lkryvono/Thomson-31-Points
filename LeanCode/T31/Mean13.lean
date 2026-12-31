module
public import T31.Budget13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open CaseGeometry Face Finset Rims Assembly
noncomputable section

variable {Y : Config} (A : Faceted Y)
def tilt (i j : Label) := Corners.ang Y i j (A.atlas.turn j i)
def center (i : Label) := 2*Real.pi/(deg A i)
def dev (i j : Label) := 10000000*(tilt A i j-center A i)

variable {A}
theorem sum_tilt (g : Ready31 A) (w : Label → ℝ) :
    total A (fun i j => w i*tilt A i j) = (∑ i, w i)*(2*Real.pi) := by
  rw [← Corners.weighted A g.geo w,← charge_sum g]
  apply sum_congr rfl
  intro s hs
  obtain ⟨i,j,k,t,rfl⟩ := Plane.order_face g hs
  have sm : Corners.Symm (fun i j k => w i * Corners.ang Y i j k) := by
    intro x y z
    dsimp only
    unfold Corners.ang product
    rw [real_inner_comm (Y y) (Y z),angle_swap]
  rw [at_charge g _ t hs,Corners.at_tile _ _ sm hs]
  simp only [tilt,t.a.next,t.rot.rot.a.next,t.rot.a.next]

theorem sum_one (g : Ready31 A) (i : Label) : ∑ j ∈ A.neighbors i, tilt A i j = 2*Real.pi := by
  have e := sum_tilt g (fun q => if i=q then 1 else 0)
  simpa [total,ite_mul,← ite_sum_zero] using e

theorem sum_zero (g : Ready31 A) (i : Label) : ∑ j ∈ A.neighbors i, dev A i j = 0 := by
  have a : (0:ℝ) < deg A i := by exact_mod_cast lt_of_lt_of_le (by decide : 0<4) (g.four i)
  unfold dev center
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_one g]
  change 10000000 * (2*Real.pi-(deg A i:ℝ)*(2*Real.pi/deg A i)) = 0
  rw [mul_div_cancel₀ _ a.ne',sub_self,mul_zero]

end
end T31.Words
