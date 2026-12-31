module
public import T31.Grip4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
def enc4 (m d : ℕ) (f : Row) (k : ℕ) (x : I) := env4 m d f k (sraw x.l) (sraw x.h)
def oneE4 (m d : ℕ) (f : Row) (k : ℕ) := env4 m d f k unit unit
variable {m d n k : ℕ} {a D : I} {x y F : ℝ} {f : Row}
theorem Units4.enc (p : Units4 m d F) (e : enc4 m d f k a = true) (h : Enc a x) :
    Encl f k (F*x) :=
  p.encl e ((val_av _).trans_le h.lo) (h.hi.trans_eq (val_av _).symm)
theorem av_unit : av (unit:ℤ) = 1 := by unfold av;rw [Int.cast_natCast,unit_cast,div_self scale_pos.ne']
theorem Units4.one (p : Units4 m d F) (e : oneE4 m d f k = true) :
    Encl f k F := by
  simpa only [av_unit,mul_one] using p.encl e le_rfl le_rfl
theorem av_neg (x : ℤ) : av (-x) = -av x := by unfold av;rw [Int.cast_neg,neg_div]
theorem av_double (x : ℤ) : av (2*x) = 2*av x := by unfold av;rw [Int.cast_mul,Int.cast_ofNat,mul_div_assoc]

def flatC (a : SideBox) := (width2 a:ℝ)/2
def amp (a : SideBox) := 2^46*width2 a
def denC := 2*unit*unit
def denD (v : ℕ) := 2*unit*(v-big)
theorem scaleC (a : SideBox) : Units4 (amp a) denC (flatC a) := by
  refine ⟨by decide,?_⟩
  rw [amp,denC,quo4,flatC]
  push_cast
  rw [unit_cast]
  field_simp [scale_pos.ne'] <;> norm_num
theorem scaleD (a : SideBox) (p : big<n) :
    Units4 (amp a) (denD n) (flatC a/val n) := by
  refine ⟨Nat.mul_pos (by decide) (Nat.sub_pos_of_lt p),?_⟩
  have E := (sub_pos.mpr (Nat.cast_lt (α:=ℝ) |>.mpr p)).ne'
  rw [amp,denD,quo4,flatC,val]
  push_cast [Nat.cast_sub p.le]
  rw [unit_cast]
  field_simp [scale_pos.ne',E] <;> norm_num
theorem breadth (a : SideBox) (lo : a.r.l≤a.r.h) :
    factor (val a.r.l) (val a.r.h) ≤ flatC a := by
  let w := a.r.h-a.r.l
  have h : (w:ℝ)*w ≤ (width2 a:ℝ)*scale := by
    have H := le_ceil (w*w) unit (by decide)
    rw [Nat.cast_mul,unit_cast] at H
    exact H
  have e : val a.r.h-val a.r.l = (w:ℝ)/scale := by
    rw [val,val,← sub_div,Nat.cast_sub lo];ring
  rw [factor,e,flatC]
  field_simp [scale_pos]
  linarith only [h]

end
end T31.One.Lane.Fix
