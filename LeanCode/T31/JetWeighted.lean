module
public import T31.JetLift

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {ep : EP} {a : ℕ → ℕ} {n i k r p b l h v z m : ℕ} {s : ℝ}

theorem pointW (t0 : validW d n i r p b = true) (sl : Slab (at40 d.kn i) (at40 d.kn (i+1)) r r s) :
    wReal d n i s ∈ Icc (2*measuredP p) (2*measuredP b) := by
  let L := at40 d.kn i
  let H := at40 d.kn (i+1)
  have lh : L<H := by unfold L H;have := sl.width;omega
  have P := sl.lo
  have Q := sl.hi
  rw [validW,show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at t0
  have A : 2*p*(H-L) ≤ interpN L H (ptW d n i) (ptW d n (i+1)) r ∧
       interpN L H (ptW d n i) (ptW d n (i+1)) r ≤ 2*b*(H-L) := by
    unfold ptW
    rw [← Nat.add_assoc]
    exact ⟨Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp t0).1,Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp t0).2⟩
  have e : scale*wReal d n i s*↑(H-L:ℕ) = interpN L H (ptW d n i) (ptW d n (i+1)) r := by
    have B := ext_end (rawW d d.w n i) (rawW d d.w n (i+1)) lh P Q
    have f : interpN L H (rawW d d.w n i) (rawW d d.w n (i+1)) r =
        big*(H-L)+interpN L H (ptW d n i) (ptW d n (i+1)) r := by
      unfold interpN rawW ptW
      rw [add_mul,add_mul,show big*(H-L) = big*(H-r)+big*(r-L) by
        rw [← mul_add];congr 1;exact (Nat.sub_add_sub_cancel Q P).symm]
      ring
    rw [f,Nat.cast_add,Nat.cast_mul,add_mul,add_right_inj] at B
    rw [le_antisymm sl.atS.2 sl.atS.1]
    exact B
  have D := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.sub_pos_of_lt lh)
  have u := Nat.cast_le (α:=ℝ) |>.mpr A.1
  have w := Nat.cast_le (α:=ℝ) |>.mpr A.2
  rw [← e,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_le_mul_iff_left₀ D] at u w
  unfold measuredP
  rw [mem_Icc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
  exact ⟨by linarith only [u],by linarith only [w]⟩

end
end T31.One.Lane.Fix
