module
public import T31.NodeAnalysis9
public import T31.LaneSupport

@[expose] public section
/-! # The determinant on one cell, from its eight corners
`gram` is concave in every squared chord with leading coefficient `-1/4`. Hence it lies above its least corner value and
below its greatest corner value plus one sixteenth of the squared spans of the squared chords. -/
namespace T31.Node
open T31.Face T31.One.Lane
noncomputable section
set_option maxHeartbeats 800000

theorem arch_low {A B S p q m : ℝ} (hA : A ≤ S) (hB : S ≤ B) (a : m ≤ -A^2/4+p*A+q) (b : m ≤ -B^2/4+p*B+q) :
    m ≤ -S^2/4+p*S+q := by
  rcases hA.eq_or_lt with rfl | lt
  · exact a
  have d : 0 < B-A := by linarith
  have h : 0 ≤ (B-A)*(-S^2/4+p*S+q-m) := by
    have e : (B-A)*(-S^2/4+p*S+q-m) = (B-S)*(-A^2/4+p*A+q-m) + (S-A)*(-B^2/4+p*B+q-m) + (S-A)*(B-S)*(B-A)/4 := by ring
    rw [e]
    have x := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr a)
    have y := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr b)
    have z := mul_nonneg (mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)) d.le
    linarith
  linarith [nonneg_of_mul_nonneg_right h d]

theorem arch_up {A B S p q M : ℝ} (hA : A ≤ S) (hB : S ≤ B) (a : -A^2/4+p*A+q ≤ M) (b : -B^2/4+p*B+q ≤ M) :
    -S^2/4+p*S+q ≤ M + (B-A)^2/16 := by
  rcases hA.eq_or_lt with rfl | lt
  · linarith [sq_nonneg (B-A)]
  have d : 0 < B-A := by linarith
  have h : 0 ≤ (B-A)*(M + (B-A)^2/16 - (-S^2/4+p*S+q)) := by
    have e : (B-A)*(M + (B-A)^2/16 - (-S^2/4+p*S+q)) = (B-S)*(M-(-A^2/4+p*A+q)) + (S-A)*(M-(-B^2/4+p*B+q)) +
        (2*S-A-B)^2*(B-A)/16 := by ring
    rw [e]
    have x := mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr a)
    have y := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr b)
    have z := mul_nonneg (sq_nonneg (2*S-A-B)) d.le
    linarith
  linarith [nonneg_of_mul_nonneg_right h d]

theorem gram_form (x y z : ℝ) : gram x y z =
    -(x^2)^2/4 + ((y^2+z^2)/2 - y^2*z^2/4)*x^2 + (y^2*z^2/2 - (y^2)^2/4 - (z^2)^2/4) := by
  simp only [gram, Δ, Jet.dot]; ring
theorem gram_turn (x y z : ℝ) : gram x y z = gram y z x := by
  simp only [gram, Δ, Jet.dot]; ring

def Segment.sqs (I : Segment) : ℝ := I.hi^2 - I.lo^2
def Segment.Pos (I : Segment) : Prop := 0 ≤ I.lo ∧ I.lo ≤ I.hi
theorem Segment.Valid.pos {I : Segment} (h : I.Valid) : I.Pos := ⟨by linarith [h.1], h.2.1.le⟩
theorem Segment.Pos.sq {I : Segment} (h : I.Pos) {x : ℝ} (m : I.inside x) : I.lo^2 ≤ x^2 ∧ x^2 ≤ I.hi^2 :=
  ⟨pow_le_pow_left₀ h.1 m.1 2, pow_le_pow_left₀ (h.1.trans m.1) m.2 2⟩

theorem line_low {I : Segment} (h : I.Pos) {x y z m : ℝ} (hx : I.inside x)
    (e : ∀ x, I.ends x → m ≤ gram x y z) : m ≤ gram x y z := by
  have a := e _ (.inl rfl)
  have b := e _ (.inr rfl)
  rw [gram_form] at a b ⊢
  exact arch_low (h.sq hx).1 (h.sq hx).2 a b
theorem line_up {I : Segment} (h : I.Pos) {x y z M : ℝ} (hx : I.inside x)
    (e : ∀ x, I.ends x → gram x y z ≤ M) : gram x y z ≤ M + I.sqs^2/16 := by
  have a := e _ (.inl rfl)
  have b := e _ (.inr rfl)
  rw [gram_form] at a b ⊢
  exact arch_up (h.sq hx).1 (h.sq hx).2 a b

/-- The least corner value bounds the determinant from below on the whole cell. -/
theorem gram_low {X Y Z : Segment} (hX : X.Pos) (hY : Y.Pos) (hZ : Z.Pos) {m : ℝ}
    (e : ∀ x y z, X.ends x → Y.ends y → Z.ends z → m ≤ gram x y z) :
    ∀ x y z, X.inside x → Y.inside y → Z.inside z → m ≤ gram x y z := by
  intro x y z hx hy hz
  refine line_low hX hx fun x' ix => ?_
  rw [gram_turn]
  refine line_low hY hy fun y' iy => ?_
  rw [gram_turn]
  refine line_low hZ hz fun z' iz => ?_
  rw [gram_turn]
  exact e _ _ _ ix iy iz

theorem gram_up {X Y Z : Segment} (hX : X.Pos) (hY : Y.Pos) (hZ : Z.Pos) {M : ℝ}
    (e : ∀ x y z, X.ends x → Y.ends y → Z.ends z → gram x y z ≤ M) :
    ∀ x y z, X.inside x → Y.inside y → Z.inside z →
      gram x y z ≤ M + Z.sqs^2/16 + Y.sqs^2/16 + X.sqs^2/16 := by
  intro x y z hx hy hz
  refine line_up hX hx fun x' ix => ?_
  rw [gram_turn]
  refine line_up hY hy fun y' iy => ?_
  rw [gram_turn]
  refine line_up hZ hz fun z' iz => ?_
  rw [gram_turn]
  exact e _ _ _ ix iy iz

/-- The range of `D = detR` on the whole cell. -/
theorem det_range {X Y Z : Segment} (hX : X.Pos) (hY : Y.Pos) (hZ : Z.Pos) {l u : ℝ} (hu : 0 ≤ u)
    (e : ∀ x y z, X.ends x → Y.ends y → Z.ends z →
      l^2 ≤ gram x y z ∧ gram x y z + Z.sqs^2/16 + Y.sqs^2/16 + X.sqs^2/16 ≤ u^2) :
    ∀ x y z, X.inside x → Y.inside y → Z.inside z → l ≤ detR x y z ∧ detR x y z ≤ u := by
  intro x y z hx hy hz
  have a := gram_low hX hY hZ (fun x y z i j k => (e x y z i j k).1) x y z hx hy hz
  have b := gram_up hX hY hZ (M := u^2 - Z.sqs^2/16 - Y.sqs^2/16 - X.sqs^2/16)
    (fun x y z i j k => by linarith [(e x y z i j k).2]) x y z hx hy hz
  exact ⟨Real.le_sqrt_of_sq_le a, Real.sqrt_le_iff.mpr ⟨hu, by linarith⟩⟩
end
end T31.Node
