module
public import T31.LabelMap
public import T31.Coupled

@[expose] public section
namespace T31.One.Lane
open Face CaseGeometry
noncomputable section

def gram (r u v : ℝ) := Δ (Jet.dot.v r) (Jet.dot.v u) (Jet.dot.v v)
def detR (r u v : ℝ) := Real.sqrt (gram r u v)
def slack (r u v : ℝ) := 4 * (1-(0.845:ℝ)^2) * gram r u v - 0.845^2*r^2*u^2*v^2

theorem support_det {r u v : ℝ} (h : P16.Domain r u v) :
    0 ≤ slack r u v ∧ 0 < gram r u v ∧ 0 < detR r u v := by
  have up : 0.845^2 * (r^2 * u^2 * v^2) ≤ 4 * gram r u v * (1-0.845^2) :=
    P16.support_cut (by norm_num) h.2.2.2.2
  have r0 : 0 < r := lt_of_lt_of_le (by norm_num) h.1.1
  have u0 : 0 < u := lt_of_lt_of_le (by norm_num) h.2.1.1
  have v0 : 0 < v := lt_of_lt_of_le (by norm_num) h.2.2.1.1
  have p : 0 < 0.845^2 * (r^2 * u^2 * v^2) := by positivity
  have s : 0 < gram r u v := by linarith only [p,up]
  refine ⟨?_,s,Real.sqrt_pos.mpr s⟩
  unfold slack
  linarith only [up]

theorem detR_eq {Y : Config} (hy : admissible Y) (i j k : Label) :
    detR (chord Y i j) (chord Y j k) (chord Y k i) = detY Y i j k := by
  unfold detR gram detY product
  rw [Labels.rev Y k i,Labels.dot_chord hy,Labels.dot_chord hy,Labels.dot_chord hy,Δ_swap]

theorem tile_support {Y : Config} {A : Faceted Y} (g : Geometry A) (b : Bounds31 Y)
    {i j k : Label} (t : {i,j,k} ∈ A.tiles) :
    0 ≤ slack (chord Y i j) (chord Y j k) (chord Y k i) ∧ 0 < detY Y i j k := by
  have q : {k,i,j} ∈ A.tiles := by
    rw [show ({k,i,j} : Finset Label) = {i,j,k} by ext; simp; tauto]
    exact t
  have d := support_det (Labels.tile_domain g b q)
  exact ⟨d.1,(detR_eq g.admiss i j k) ▸ d.2.2⟩
end
end T31.One.Lane

-- The local theorem audit includes private lemmas.
