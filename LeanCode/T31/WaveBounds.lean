module
public import T31.WaveTest
public import T31.WaveRead

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set
structure SpanK (d : Data) (k : ℕ) : Prop where
  width : 128 + at40 d.kn k ≤ geometry d (k+1)
  trim : geometry d (k+1) ≤ at40 d.kn (k+1)
  last : k+1 < d.k

theorem spanK {d : Data} (h : knots d = true) {k : ℕ} (a : k<d.k-1) : SpanK d k := by
  simp only [knots,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  have t := Nat.le_of_ble_eq_true (forall_ok h.2 k a)
  change 128+geometry d k ≤ geometry d (k+1) at t
  have u : geometry d k = at40 d.kn k := by
    have e : Nat.beq k (d.k-1) = false := Bool.eq_false_iff.mpr (fun x => by
      have := Nat.eq_of_beq_eq_true x;omega)
    unfold geometry
    rw [show Nat.sub d.k 1 = d.k-1 from rfl,e];rfl
  rw [u] at t
  refine ⟨t,?_,by omega⟩
  unfold geometry
  cases z : Nat.beq (k+1) (Nat.sub d.k 1)
  · exact le_rfl
  have x := Nat.eq_of_beq_eq_true z
  rw [x]
  exact h.1.2

def Locations (m : ℕ) := 51900000000 ≤ at40 m 0 ∧ at40 m 0 ≤ 106230000000
theorem Locations.real {m : ℕ} (u : Locations m) :
    measuredP (at40 m 0) ∈ Icc (0.519:ℝ) 1.0623 := by
  have a : (51900000000:ℝ) ≤ at40 m 0 := by exact_mod_cast u.1
  have b : (at40 m 0:ℝ) ≤ 106230000000 := by exact_mod_cast u.2
  unfold measuredP scale
  constructor <;> linarith only [a,b]
theorem Locations.max {m : ℕ} (u : Locations m) : at40 m 0 ≤ 2*unit :=
  u.2.trans (by decide)
theorem Locations.pos {m : ℕ} (u : Locations m) : 0< at40 m 0 := lt_of_lt_of_le (by decide) u.1

theorem fixedR_ok {m h : ℕ} (a : Wave.fixedR m h = true) :
    Locations m ∧ measuredP (at40 m 1) ≤ (measuredP (at40 m 0))⁻¹/2 ∧
    DenData (m >>> 80) (measuredP (at40 m 0)) := by
  unfold Wave.fixedR at a
  have t := unbind a
  simp only [Bool.and_eq_true,Nat.ble_eq] at t
  obtain ⟨⟨⟨x,y⟩,z⟩,v⟩ := t
  have u : Locations m := ⟨x,y⟩
  refine ⟨u,?_,inv_ok le_rfl le_rfl u.pos u.real v⟩
  change 2*at40 m 0*at40 m 1 ≤ unit*unit at z
  have b := (Nat.cast_le (α:=ℝ)).mpr z
  simp only [Nat.cast_mul,Nat.cast_ofNat,unit_cast] at b
  have r : 0 < (at40 m 0:ℝ) := Nat.cast_pos.mpr u.pos
  unfold measuredP
  field_simp [scale_pos]
  linarith only [b]

def strideR (d : Data) (k : ℕ) := (geometry d (k+1)-at40 d.kn k+127)/128
def nodeR4 (d : Data) (k j : ℕ) :=
  at40 d.kn k + (geometry d (k+1)-at40 d.kn k)*j/128

theorem col_ok {d : Data} {k j : ℕ} {t : Tables}
    (loc : Locations (t.mesh (k*128+j))) (p : Wave.col d k j t.mesh t.span = true) :
    at40 (t.mesh (k*128+j)) 0 = nodeR4 d k j ∧
    PolyRow (t.mesh (k*128+j)) (t.span k) (strideR d k) := by
  unfold Wave.col at p
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at p
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp p
  exact ⟨Nat.eq_of_beq_eq_true a,poly_ok loc.max b⟩

end
end T31.One.Lane.Fix
