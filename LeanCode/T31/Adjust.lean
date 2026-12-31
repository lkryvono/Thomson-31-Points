module
public import T31.HarmData

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One
open Finset Cert
open scoped RealInnerProductSpace
noncomputable section

def c1 (d : Data) (q : ℕ) := ((raised d q d.mu 0:ℝ)-d.mu) / scale
def c2 (d : Data) := -((lowered d.mu 1:ℝ)/scale)
def residual (d : Data) (Y : Config) (i j : Label) : ℝ :=
  (chord Y i j)⁻¹ - ∑ l : Fin 24,
    2 * (((chargeM d l i j:ℝ)/scale) * Zonal.P (l.val+1) ⟪Y i, Y j⟫)
theorem c1_err (d : Data) (i j : Label) :
    |c1 d (pid i j) - (d.mu:ℝ)/scale * center d i j| ≤ 1/scale := by
  let k := at40 d.C (pid i j)
  let r := raised d (pid i j) d.mu 0
  have up : r*unit ≤ d.mu*k + unit := by unfold r k raised unit; simp only [if_true]; omega
  have dn : d.mu*k ≤ r*unit + unit := by unfold r k raised unit; simp only [if_true]; omega
  have lo := Nat.cast_le (α:=ℝ) |>.mpr up
  have hi := Nat.cast_le (α:=ℝ) |>.mpr dn
  have z : center d i j = ((k:ℝ)-100000000000)/scale := by
    unfold center Ball.Cert.Packed.entry
    push_cast
    rfl
  change |((r:ℝ)-d.mu)/scale - _| ≤ _
  rw [z]
  unfold scale unit at *
  push_cast at lo hi
  apply abs_le.mpr
  constructor <;> linarith only [lo,hi]

theorem c2_err (d : Data) :
    |c2 d + ((d.mu:ℝ)/scale)/3| ≤ 1/scale := by
  let r := lowered d.mu 1
  have up : 3*r ≤ d.mu+3 := by unfold r lowered; simp; omega
  have dn : d.mu ≤ 3*r + 3 := by unfold r lowered; simp; omega
  have lo := Nat.cast_le (α:=ℝ) |>.mpr up
  have hi := Nat.cast_le (α:=ℝ) |>.mpr dn
  push_cast at lo hi
  change |-((r:ℝ)/scale) + _| ≤ _
  unfold scale
  apply abs_le.mpr
  constructor <;> linarith only [lo,hi]

theorem ext_eq (d : Data) (l : Fin 24) {i j : Label} (ij : i < j) :
    extended d l i j = (chargeM d l i j:ℝ)/scale +
      (if l=0 then c1 d (pid i j) else 0) + (if l=1 then c2 d else 0) := by
  by_cases z : l = 0
  · subst l
    simp [extended,adjusted,chargeM,c1,lowered,ij.ne]
    ring
  by_cases o : l = 1
  · subst l
    simp [extended,adjusted,chargeM,c2,lowered,raised,ij.ne]
    ring
  have zn : l.val ≠ 0 := fun p => z (Fin.ext p)
  have onv : l.val ≠ 1 := fun p => o (Fin.ext p)
  by_cases b : l.val < 7 <;> simp [extended,chargeM,adjusted,lowered,raised,z,o,zn,onv,b]

theorem residual_eq (d : Data) (Y : Config) (h : Checked d) {i j : Label} (ij : i < j) :
    (harmonicData d h).val Y i j = ((chord Y i j)⁻¹-residual d Y i j) +
      2*(c1 d (pid i j) * Zonal.P 1 ⟪Y i,Y j⟫ + c2 d * Zonal.P 2 ⟪Y i,Y j⟫) := by
  unfold Harmonic.val residual
  rw [sub_sub_cancel]
  simp only [harmonicData,fun l => ext_eq d l ij,add_mul,mul_add,sum_add_distrib,
    ite_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  simp only [Fin.val_zero,Fin.val_one]
  ring
end
end T31.One
