module
public import T31.R6.Cost

@[expose] public section

namespace T31.Rims.Plane
open CaseGeometry Face Finset Assembly
noncomputable section
set_option maxHeartbeats 1000000
variable {Y : Config} {A : Faceted Y} {c L : Label → ℕ} {P : Plane} {p : Price} {u : Tr}

theorem order_face (g : Ready31 A) {s} (hs : s ∈ A.tiles) :
    ∃ i j k, A.atlas.Tri j i k ∧ s = {i,j,k} := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp (A.tile_card hs)
  have t := A.tile_triangle ij ik jk hs
  rcases g.sphere.clique (x:=j) (u:=i) (y:=k) (g.sphere.rev t.2.2.2.1)
    (g.sphere.rev t.2.2.2.2.2) (g.sphere.rev t.2.2.2.2.1) with a|b
  · exact ⟨i,j,k,a,rfl⟩
  exact ⟨i,k,j,b,by ext;simp;tauto⟩

theorem hull (g : Ready31 A) (b : Bounds31 Y) (co : Coloring A c P.cap)
    (lab : ∀ i, P.labels (c i) (L i)) (h : P.Continuous p u) (sec : P.sectors) :
    (P.base:ℝ) + (∑ i, P.net A c L i) - 58*P.fee ≤ P16.S * energy Y := by
  have flew : total A (P.flux A c u) = 0 := by
    apply cancel g
    intro i j _
    unfold flux wire
    rw [h.reverse (c i),Labels.rev Y i j]
    ring
  have one (s) (hs : s ∈ A.tiles) :
      charge A (P.credit A c L) s + charge A (P.flux A c u) s -
        Corners.bill (P.incline (Y:=Y) L) A s ≤ P16.S*p.tileValue A s + P.fee := by
    obtain ⟨i,j,k,t,rfl⟩ := order_face g hs
    exact single g b co lab h sec t hs
  have hw : (∑ s ∈ A.tiles, Corners.bill (P.incline (Y:=Y) L) A s) = (∑ i, P.weight L i) * (2*Real.pi) :=
    Corners.weighted A g.geo (P.weight L)
  have bound := sum_le_sum one
  rw [sum_sub_distrib,sum_add_distrib,charge_sum g,charge_sum g,flew,
    hw,sum_add_distrib,← mul_sum,sum_const,g.tiles,nsmul_eq_mul] at bound
  simp only [net,sum_sub_distrib,← sum_mul]
  have pay := mul_le_mul_of_nonneg_left (p.hull_bound A g.geo h.valid) P16.pos.le
  rw [mul_add] at pay
  unfold total at bound
  push_cast at bound
  linarith only [bound,pay,h.baseline]

/-- Every named hypothesis left here is independent of the actual configuration. -/
theorem impossible (hy : minimizes Y) (g : Ready31 A) (b : Bounds31 Y)
    (co : Coloring A c P.cap) (h : P.Continuous p u) (sec : P.sectors)
    (target : Label → ℤ)
    (stars : ∀ i, ∃ l, P.labels (c i) l ∧
      (target i:ℝ) ≤ P.net A c (fun _ => l) i)
    (margin : 3855308390000 ≤ P.base + (∑ i, target i) - 58 * P.fee) : False := by
  choose L label cost using stars
  have z := hull g b co label h sec
  have e : (∑ i, (target i:ℝ)) ≤ ∑ i, P.net A c L i := sum_le_sum fun i _ => cost i
  have k : (3855308390000:ℝ) ≤ P.base + (∑ i, (target i:ℝ)) - 58 * P.fee := by exact_mod_cast margin
  unfold P16.S at z
  linarith only [z,e,k,Orbit.minimum_ceiling hy]

end
end T31.Rims.Plane
