module
public import T31.KnotRules

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def sraw (n : ℕ) : ℤ := (n:ℤ)-big
def av (x : ℤ) := (x:ℝ)/scale
def quo4 (m d : ℕ) := (m:ℝ)*scale*scale/((d:ℝ)*2^46)
def up4 (m d n : ℕ) (x : ℤ) :=
  decide (x*(m:ℤ) ≤ ((n:ℤ)-ctr)*(d:ℤ))
def precise4 (m d n : ℕ) (x : ℤ) :=
  up4 m d n x && decide (((n:ℤ)-ctr-1)*(d:ℤ) ≤ x*(m:ℤ))
def env4 (m d : ℕ) (f : Row) (k : ℕ) (l h : ℤ) :=
  up4 m d (f k) h && up4 m d (f (k+1)) (-l)
def part4 (m d : ℕ) (f : Row) (k : ℕ) (x : ℤ) :=
  precise4 m d (f k) (max x 0) && precise4 m d (f (k+1)) (min x 0)
variable {m d n k : ℕ} {x l h : ℤ} {y F : ℝ} {f : Row}
structure Units4 (m d : ℕ) (F : ℝ) : Prop where
  pos : 0<d
  repr : F = quo4 m d
theorem Units4.nn (e : Units4 m d F) : 0 ≤ F := by
  rw [e.repr,quo4];have := scale_pos;positivity
theorem Units4.upper (p : Units4 m d F) (e : up4 m d n x = true) :
    F*av x ≤ coefR n := by
  have P := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true e)
  push_cast at P
  rw [p.repr,quo4,av,coefR,radix]
  have D := Nat.cast_pos (α:=ℝ) |>.mpr p.pos
  field_simp [scale_pos]
  linarith only [P]
theorem Units4.precise (p : Units4 m d F) (e : precise4 m d n x = true) :
    Ceiled n (F*av x) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  refine ⟨p.upper a,?_⟩
  have P := (Int.cast_le (R:=ℝ)).mpr (of_decide_eq_true b)
  push_cast at P
  rw [p.repr,quo4,av,coefR,radix]
  have D := Nat.cast_pos (α:=ℝ) |>.mpr p.pos
  field_simp [scale_pos]
  linarith only [P]
theorem Units4.encl (p : Units4 m d F) (e : env4 m d f k l h = true)
    (a : av l ≤ y) (b : y≤av h) : Encl f k (F*y) := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp e
  refine ⟨(mul_le_mul_of_nonneg_left b p.nn).trans (p.upper u),?_⟩
  have h := p.upper v
  rw [show av (-l) = -av l by unfold av;rw [Int.cast_neg,neg_div],mul_neg] at h
  exact (neg_le_neg (mul_le_mul_of_nonneg_left a p.nn)).trans h
theorem Units4.parts (p : Units4 m d F) (e : part4 m d f k x = true) :
    Parts f k (F*av x) := by
  have mono : Monotone (fun x => F*av x) := fun x y h =>
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Int.cast_le.mpr h) scale_pos.le) p.nn
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  have h : F*av 0 = 0 := by simp [av]
  have q := p.precise a
  have r := p.precise b
  rw [show F*av (max x 0) = max (F*av x) (F*av 0) from mono.map_max,h] at q
  rw [show F*av (min x 0) = min (F*av x) (F*av 0) from mono.map_min,h] at r
  exact ⟨q,r⟩
theorem val_av (n : ℕ) : av (sraw n) = val n := by unfold av sraw val;push_cast;rfl

end
end T31.One.Lane.Fix
