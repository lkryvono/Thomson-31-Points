module
public import T31.FanUnique

@[expose] public section

/-! The two regimes of the chord length. No restriction is needed on edges
which are charged a nonpositive amount. -/
namespace T31
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

def Eligible (R S : ℝ) : Prop := S-R < 1.23 ∨ (0.70 ≤ R ∧ S-R < 1.47)

namespace Unique
theorem conv {c u v P Q s t : ℝ} (c1 : 0 < 1 - c ^ 2) (s0 : s ≠ 0) (t0 : t ≠ 0)
    (hs : s ^ 2 = (1 - c ^ 2) * (1 - u ^ 2) - (P - c * u) ^ 2) (ht : t ^ 2 = (1 - c ^ 2) * (1 - v ^ 2) - (Q - c * v) ^ 2)
    (X : 0 < P - c * u) (h : 0 ≤ Q - c * v ∨ (1 - u ^ 2) * (Q - c * v) ^ 2 < (1 - v ^ 2) * (P - c * u) ^ 2) :
    0 < |t| * (P - c * u) + |s| * (Q - c * v) := by
  have s1 := abs_pos.mpr s0; have t1 := abs_pos.mpr t0
  rcases le_or_gt 0 (Q - c * v) with z | z
  · have := mul_pos t1 X; have := mul_nonneg s1.le z; linarith
  · have h := h.resolve_left (not_le.mpr z)
    by_contra! bad
    have a0 := mul_pos t1 X
    have le : |t| * (P - c * u) ≤ |s| * -(Q - c * v) := by linarith
    have sq := mul_self_le_mul_self a0.le le
    have e1 : |t| * (P - c * u) * (|t| * (P - c * u)) = t ^ 2 * (P - c * u) ^ 2 := by rw [← sq_abs t]; ring
    have e2 : |s| * -(Q - c * v) * (|s| * -(Q - c * v)) = s ^ 2 * (Q - c * v) ^ 2 := by rw [← sq_abs s]; ring
    rw [e1, e2, hs, ht] at sq
    have := mul_pos c1 (sub_pos.mpr h)
    linarith

theorem side_sq {a b p : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    sideMap a b p ^ 2 = (1 - ⟪a, b⟫ ^ 2) * (1 - ⟪a, p⟫ ^ 2) - (⟪b, p⟫ - ⟪a, b⟫ * ⟪a, p⟫) ^ 2 := by
  have e : sideMap a b p = PhysicalFace.oriented a b p := rfl
  rw [e, PhysicalFace.oriented_sq _ _ _ ha hb hp]; ring

theorem side_sq' {a b p : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) :
    sideMap a b p ^ 2 = (1 - ⟪b, a⟫ ^ 2) * (1 - ⟪b, p⟫ ^ 2) - (⟪a, p⟫ - ⟪b, a⟫ * ⟪b, p⟫) ^ 2 := by
  rw [side_sq ha hb hp, real_inner_comm a b]; ring
end Unique

namespace Unique
def sine (u : ℝ) := Real.sqrt (1-u^2)

def InRange (u : ℝ) : Prop := 0.37 ≤ u ∧ u ≤ 0.87

theorem sine_spec {u : ℝ} (h : InRange u) : sine u ^ 2 = 1-u^2 ∧ 0.493 ≤ sine u := by
  obtain ⟨hl,hu⟩ := h
  have b : 0.493^2 ≤ 1 - u^2 := by nlinarith
  have e : sine u ^ 2 = 1-u^2 := Real.sq_sqrt (by linarith)
  exact ⟨e,by nlinarith [show 0 ≤ sine u from Real.sqrt_nonneg _]⟩

theorem sine_lip {u v : ℝ} (hu : InRange u) (hv : InRange v) (uv : u ≤ v) :
    0 ≤ sine u - sine v ∧ sine u - sine v ≤ 1.766 * (v-u) := by
  obtain ⟨a,b⟩ := sine_spec hu
  obtain ⟨c,d⟩ := sine_spec hv
  obtain ⟨ul,uh⟩ := hu
  obtain ⟨vl,vh⟩ := hv
  have eq : (sine u - sine v)*(sine u + sine v) = (v-u)*(v+u) := by linarith
  have s : 0 < sine u + sine v := by linarith
  refine ⟨nonneg_of_mul_nonneg_left (eq.trans_ge (mul_nonneg (sub_nonneg.mpr uv)
    (show 0 ≤ v+u by linarith))) s,?_⟩
  apply le_of_mul_le_mul_right _ s
  rw [eq,mul_assoc,mul_left_comm (1.766:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr uv)

/-- A positive cosine sum is enough for the signed determinant inequality.
The last step is T28's squared comparison. -/
theorem signed_of_cos {c u v P Q s t : ℝ} (hc : 0 < 1-c^2) (hu : InRange u) (hv : InRange v)
    (s0 : s ≠ 0) (t0 : t ≠ 0)
    (hs : s^2 = (1-c^2)*(1-u^2)-(P-c*u)^2)
    (ht : t^2 = (1-c^2)*(1-v^2)-(Q-c*v)^2)
    (h : 0 < (P-c*u)*sine v + (Q-c*v)*sine u) :
    0 < |t| * (P-c*u) + |s| * (Q-c*v) := by
  have aux {a b x y : ℝ} (ha : InRange a) (hb : InRange b)
      (xy : 0 < x*sine b + y*sine a) (hy : y ≤ 0) :
      0 < x ∧ (1-a^2)*y^2 < (1-b^2)*x^2 := by
    obtain ⟨p,q⟩ := sine_spec ha
    obtain ⟨r,z⟩ := sine_spec hb
    have ep : 0 < sine a := by linarith
    have eq : 0 < sine b := by linarith
    have hy' := mul_nonpos_of_nonpos_of_nonneg hy ep.le
    have sn : 0 ≤ -(y*sine a) := by linarith
    have sq := mul_self_lt_mul_self sn (show -(y*sine a) < x*sine b by linarith)
    refine ⟨pos_of_mul_pos_left (by linarith : 0 < x*sine b) eq.le,?_⟩
    rw [←p,←r]
    linarith
  rcases le_or_gt (Q-c*v) 0 with y|y
  · have h' := aux hu hv h y
    exact conv hc s0 t0 hs ht h'.1 (.inr h'.2)
  rw [add_comm]
  apply conv hc t0 s0 ht hs y
  rcases le_total 0 (P-c*u) with z|z
  · exact .inl z
  · exact .inr (aux hv hu (by rwa [add_comm]) z).2

theorem ordered_estimate {c u v P Q s : ℝ} (hc : InRange c) (hu : InRange u) (hv : InRange v)
    (uv : u ≤ v) (hs : s^2 = (1-c^2)*(1-u^2)-(P-c*u)^2)
    (bad : (P-c*u)*sine v + (Q-c*v)*sine u ≤ 0) :
    u+v+P+Q ≤ (1+c)*(u+v) + sine c * (1.766 * (v-u)) := by
  obtain ⟨e,f⟩ := sine_spec hu
  obtain ⟨g,h⟩ := sine_spec hc
  have u0 : 0 < sine u := by linarith
  have c0 : 0 < sine c := by linarith
  have sq : (P-c*u)^2 ≤ (sine c * sine u)^2 := by
    rw [mul_pow,e,g]
    linarith [sq_nonneg s]
  have low : P-c*u ≤ sine c*sine u := by nlinarith [mul_pos c0 u0]
  obtain ⟨a,b⟩ := sine_lip hu hv uv
  have q := mul_le_mul_of_nonneg_right low a
  have p := mul_le_mul_of_nonneg_left b (mul_pos c0 u0).le
  apply le_of_mul_le_mul_right _ u0
  linarith only [q,p,bad]

set_option maxHeartbeats 600000 in
theorem eligible_scalar {c u v P Q s t : ℝ} (hc : InRange c) (hu : InRange u) (hv : InRange v)
    (s0 : s ≠ 0) (t0 : t ≠ 0)
    (hs : s^2 = (1-c^2)*(1-u^2)-(P-c*u)^2)
    (ht : t^2 = (1-c^2)*(1-v^2)-(Q-c*v)^2)
    (el : Eligible (2 - 2*c) (8-2*(u+v+P+Q))) :
    0 < |t| * (P-c*u) + |s| * (Q-c*v) := by
  obtain ⟨e,f⟩ := sine_spec hc
  apply signed_of_cos (by nlinarith) hu hv s0 t0 hs ht
  by_contra! bad
  have rule {a b X Y r : ℝ} (ha : InRange a) (hb : InRange b)
      (ab : a ≤ b) (hr : r^2 = (1-c^2)*(1-a^2)-(X-c*a)^2)
      (le : (X-c*a)*sine b + (Y-c*b)*sine a ≤ 0)
      (charge : Eligible (2 - 2*c) (8-2*(a+b+X+Y))) : False := by
    have upper := ordered_estimate hc ha hb ab hr le
    obtain ⟨cl,ch⟩ := hc
    obtain ⟨al,ah⟩ := ha
    obtain ⟨bl,bh⟩ := hb
    have p := mul_le_mul_of_nonneg_left bh (by linarith : 0 ≤ 2*(1+c))
    rcases le_or_gt 0.52 c with cl'|ch'
    · have h : sine c ≤ 0.855 := by nlinarith
      have q := mul_le_mul_of_nonneg_right (by linarith : sine c*1.766 ≤ 1+c) (sub_nonneg.mpr ab)
      rcases charge with h1|⟨h1,h2⟩ <;> linarith
    · have h : sine c ≤ 0.930 := by nlinarith
      have q := mul_le_mul_of_nonneg_right (by linarith : sine c*1.766 ≤ 1+c+0.273) (sub_nonneg.mpr ab)
      rcases charge with h1|⟨h1,h2⟩ <;> linarith
  rcases le_total u v with uv|vu
  · exact rule hu hv uv hs bad el
  · apply rule hv hu vu ht (by rwa [add_comm])
    rwa [show v+u+Q+P = u+v+P+Q by ring]

end Unique
end
end T31

-- The local theorem audit includes private lemmas.
