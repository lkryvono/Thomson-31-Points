module
public import T31.Spot4
public import T31.FixBase

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set
def rise (l r a b : ℕ) := ((b:ℝ)-a)/((r:ℝ)-l)
def ext (l r a b : ℕ) : Jet :=
  ⟨fun s => val a + rise l r a b * (s-measuredP l),fun _ => rise l r a b,fun _ => 0⟩
theorem ext_at (l r a b : ℕ) (s : ℝ) : (ext l r a b).At s := by
  constructor
  · have u := (((hasDerivAt_id' s).sub_const (measuredP l)).const_mul (rise l r a b)).const_add (val a)
    rw [mul_one] at u
    exact u
  exact hasDerivAt_const _ _

theorem ext_mix {l r : ℕ} (a b : ℕ) (lt : l<r) (t : ℝ) :
    (ext l r a b).v (mixR t (measuredP l) (measuredP r)) = mixR t (val a) (val b) := by
  have p := (sub_pos.mpr (Nat.cast_lt (α:=ℝ) |>.mpr lt)).ne'
  simp only [ext,mixR,val,rise,measuredP]
  field_simp [scale_pos.ne']
  ring

theorem ext_mid {l r : ℕ} (a b : ℕ) (x y : ℝ) (t : ℝ) :
    (ext l r a b).v (mixR t x y) = mixR t ((ext l r a b).v x) ((ext l r a b).v y) := by
  simp only [ext,mixR]
  ring

theorem enclose_div {u v n : ℕ} {x : ℝ} (p : 0<n)
    (a : (u:ℝ) ≤ (big + scale*x)*n) (b : ((big:ℝ) + scale*x)*n ≤ v) :
    Enc ⟨u/n,(v+n-1)/n⟩ x := by
  have q : 0 < (n:ℝ) := Nat.cast_pos.mpr p
  have h := le_ceil v n p
  rw [show v+(n-1)=v+n-1 by omega] at h
  have l := le_of_mul_le_mul_right ((floor_le u n).trans a) q
  have r := le_of_mul_le_mul_right (b.trans h) q
  constructor
  · change val (u/n) ≤ x
    rw [val,div_le_iff₀ scale_pos];linarith
  change x ≤ val ((v+n-1)/n)
  rw [val,le_div_iff₀ scale_pos];linarith

def interpN (l r a b t : ℕ) := a*(r-t)+b*(t-l)
theorem ext_end {l r t : ℕ} (a b : ℕ) (lt : l<r) (u : l≤t) (v : t≤r) :
    ((big:ℝ)+scale*(ext l r a b).v (measuredP t))*↑(r-l:ℕ) = interpN l r a b t := by
  have p := (sub_pos.mpr (Nat.cast_lt (α:=ℝ) |>.mpr lt)).ne'
  simp only [interpN,ext,rise,measuredP,val,Nat.cast_add,Nat.cast_mul,Nat.cast_sub lt.le,
    Nat.cast_sub u,Nat.cast_sub v]
  field_simp [scale_pos.ne']
  ring

end
end T31.One.Lane.Fix
