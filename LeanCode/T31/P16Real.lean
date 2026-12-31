module
public import T31.CellLower
public import T31.Price31

@[expose] public section
namespace T31.Face.P16
noncomputable section
open CaseGeometry Jet

abbrev Wt := ℕ → ℤ
abbrev Tr := ℕ → ℝ → ℝ
def S : ℝ := 10^10
theorem pos : 0 < S := by norm_num [S]

def Domain (r u v : ℝ) :=
  r ∈ Set.Icc (0.519:ℝ) 1.0623 ∧ u ∈ Set.Icc (0.519:ℝ) 1.0623 ∧
  v ∈ Set.Icc (0.519:ℝ) 1.0623 ∧ (r ≤ 0.850 ∨ u ≤ 0.850 ∨ v ≤ 0.850) ∧
  0 ≤ supportPoly (dot.v r) (dot.v u) (dot.v v) 0.845

def corner (W : Wt) (T : Tr) (i : ℕ) (r u v : ℝ) :=
  (W (i/9):ℝ) * (angle (dot.v r) (dot.v u) (dot.v v) - 1.12) + T (i%9) r

def score (p : Price) (W : Wt) (T : Tr) (i j k : ℕ) (r u v : ℝ) :=
  S * p.F r u v + corner W T i r u v + corner W T j u v r + corner W T k v r u

def valid (p : Price) (W : Wt) (T : Tr) (i j k : ℕ) (fee : ℤ) :=
  ∀ r u v, Domain r u v → (fee:ℝ) ≤ score p W T i j k r u v

theorem support_cut {r u v h : ℝ} (hh : h^2 < 1)
    (dom : 0 ≤ supportPoly (dot.v r) (dot.v u) (dot.v v) h) :
    h^2 * (r^2 * u^2 * v^2) ≤ 4 * Δ (dot.v r) (dot.v u) (dot.v v) * (1-h^2) := by
  have hp := sub_pos.mpr hh
  have hf := mul_nonneg dom hp.le
  rw [← sub_nonneg]
  have he : 4 * Δ (dot.v r) (dot.v u) (dot.v v) * (1-h^2) - h^2 * (r^2 * u^2 * v^2) =
      4 * (supportPoly (dot.v r) (dot.v u) (dot.v v) h * (1-h^2)) := by
    simp only [supportPoly,Δ,dot]
    field_simp
    ring
  rw [he]
  exact mul_nonneg (by norm_num) hf

variable {p : Price} {W : Wt} {T : Tr} {i j k : ℕ} {r u v : ℝ} {a b c : Branch}
def Fits (a : Branch) (p : Price) (W : Wt) (T : Tr) (i : ℕ) (r : ℝ) : Prop :=
  a.Matches p r ∧ S*a.w = (W (i/9):ℝ) ∧
  S*a.tr.v r = T (i%9) r - (W (i/9):ℝ)*1.12

theorem physical (ha : Fits a p W T i r) (hb : Fits b p W T j u) (hc : Fits c p W T k v) :
    S*Branch.value a b c r u v = score p W T i j k r u v := by
  rw [Branch.physical ha.1 hb.1 hc.1]
  unfold score corner
  linear_combination ha.2.2 + hb.2.2 + hc.2.2 +
    angle (dot.v r) (dot.v u) (dot.v v) * ha.2.1 +
    angle (dot.v u) (dot.v v) (dot.v r) * hb.2.1 +
    angle (dot.v v) (dot.v r) (dot.v u) * hc.2.1

def side (W : Wt) (T : Tr) (p : Price) (i : ℕ) (r u v : ℝ) :=
  S*p.part r u v + corner W T i r u v
theorem side_swap (W : Wt) (T : Tr) (p : Price) (i : ℕ) (r u v : ℝ) :
    side W T p i r v u = side W T p i r u v := by
  unfold side corner Price.part
  rw [angle_swap,add_comm (v^2),mul_comm v u]
  split <;> ring

def Point (p : Price) (W : Wt) (T : Tr) (fee : ℤ) (i j k : ℕ) (r u v : ℝ) :=
  (fee:ℝ) ≤ side W T p i r u v + side W T p j u v r + side W T p k v r u

theorem point_iff (p : Price) (W : Wt) (T : Tr) (fee : ℤ) (i j k : ℕ) (r u v : ℝ) :
    Point p W T fee i j k r u v ↔ (fee:ℝ) ≤ score p W T i j k r u v := by
  unfold Point side score Price.F
  ring_nf

variable {fee : ℤ}
theorem Domain.swap (h : Domain r u v) : Domain u r v := by
  obtain ⟨a,b,c,t,g⟩ := h
  refine ⟨b,a,c,by tauto,?_⟩
  have e : supportPoly (dot.v u) (dot.v r) (dot.v v) 0.845 =
      supportPoly (dot.v r) (dot.v u) (dot.v v) 0.845 := by unfold supportPoly; ring
  exact e.symm ▸ g
theorem Domain.rot (h : Domain r u v) : Domain u v r := by
  obtain ⟨a,b,c,t,g⟩ := h
  refine ⟨b,c,a,by tauto,?_⟩
  have e : supportPoly (dot.v u) (dot.v v) (dot.v r) 0.845 =
      supportPoly (dot.v r) (dot.v u) (dot.v v) 0.845 := by unfold supportPoly; ring
  exact e.symm ▸ g
theorem Point.swap (h : Point p W T fee i j k r u v) : Point p W T fee j i k u r v := by
  unfold Point at *
  rw [side_swap W T p j u,side_swap W T p i r,side_swap W T p k v,add_comm (side W T p j _ _ _)]
  exact h
theorem Point.rot (h : Point p W T fee i j k r u v) : Point p W T fee j k i u v r := by
  unfold Point at *
  rw [add_comm _ (side W T p i _ _ _), ← add_assoc]
  exact h
end
end T31.Face.P16
