module
public import T31.WaveMesh

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Z
variable {d : Data} {t : Tables} {k i j : ℕ} {a : ℕ → ℕ}
theorem SpanK.delta (v : SpanK d k) (j : ℕ) :
    nodeR4 d k j < nodeR4 d k (j+1) ∧ nodeR4 d k (j+1) ≤ nodeR4 d k j+strideR d k := by
  unfold nodeR4 strideR
  rw [Nat.mul_succ]
  have h := v.width
  omega

theorem SpanK.last_eq (v : SpanK d k) : nodeR4 d k 128 = geometry d (k+1) := by
  have h := v.width
  unfold nodeR4
  omega

def gVal (d : Data) (k j : ℕ) := measuredP (nodeR4 d k j)
def endVal (d : Data) (k : ℕ) := measuredP (geometry d (k+1))

theorem SpanK.deltaR (v : SpanK d k) (j : ℕ) :
    gVal d k j < gVal d k (j+1) ∧ gVal d k (j+1)-gVal d k j ≤ measuredP (strideR d k) := by
  obtain ⟨x,y⟩ := v.delta j
  unfold gVal measuredP
  rw [← sub_div,div_le_div_iff_of_pos_right scale_pos,sub_le_iff_le_add',
    ← Nat.cast_add,Nat.cast_le]
  exact ⟨div_lt_div_of_pos_right (Nat.cast_lt.mpr x) scale_pos,y⟩

theorem SpanK.segment (v : SpanK d k) {s : ℝ} (u : s ∈ Icc (knot d k) (endVal d k)) :
    ∃ j, j<128 ∧ s ∈ Icc (gVal d k j) (gVal d k (j+1)) := by
  have h1 : gVal d k 0 = knot d k := by simp [gVal,nodeR4,measuredP,knot]
  have h2 : gVal d k 128 = endVal d k := by rw [gVal,v.last_eq];rfl
  suffices f : ∀ n : ℕ, s ≤ gVal d k (n+1) → ∃ j, j<n+1 ∧ s ∈ Icc (gVal d k j) (gVal d k (j+1)) by
    exact f 127 (h2.symm ▸ u.2)
  intro n
  induction n with
  | zero =>
    intro h
    exact ⟨0,by decide,by rw [h1];exact u.1,h⟩
  | succ n ih =>
    intro h
    rcases le_total s (gVal d k (n+1)) with e|e
    · obtain ⟨j,l,w⟩ := ih e
      exact ⟨j,by omega,w⟩
    exact ⟨n+1,by omega,e,h⟩

theorem Sensor.gVal (s : Sensor d t a) (p : k<d.k-1) (u : j ≤ 128) :
    Fix.gVal d k j ∈ Icc (0.519:ℝ) 1.0623 := by
  have v := s.atNode p u
  rw [Fix.gVal,← v.adr]
  exact v.loc.real

theorem Sensor.P2node (s : Sensor d t a) (p : k<d.k-1) (u : j ≤ 128)
    (hi : i<24) :
    -channel104 (t.span k) i + bound (i+1) * (measuredP (strideR d k))^2 / 8 ≤
    P2 (i+1) (Fix.gVal d k j) := by
  have v := s.atNode p u
  rw [Fix.gVal,← v.adr]
  exact (v.poly.eval _ hi).2

end
end T31.One.Lane.Fix
