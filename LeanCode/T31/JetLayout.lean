module
public import T31.JetRegion

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {ep : EP} {a : ℕ → ℕ} {n i k r p b l h v z m : ℕ} {s : ℝ}

def fld (z i : ℕ) := rdS (at56 z i)
structure Lines6 (z y : ℕ) : Prop where
  lo : fld z 0 = -lc y 6
  hi : fld z 1 = lc y 7
  dl : fld z 2 = -lc y 8
  dh : fld z 3 = lc y 9
  al : fld z 4 = -lc y 10
  bl : fld z 5 = -lc y 11
theorem rd_neg {x y : ℕ} (h : x+y=2*U) : rdS x = -rdS y := by
  have p := congrArg (fun z : ℕ => (z:ℝ)) h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold rdS
  rw [← neg_div]
  congr 1
  linarith

theorem StripTest.six (u : StripTest d t ep m i l h v z) : Lines6 z (atN v 768 0) := by
  have H := u.layout
  simp only [projFields,Bool.and_eq_true,Nat.beq_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨g,f⟩,x⟩,y⟩,p⟩,q⟩,_⟩,_⟩,_⟩ := H
  exact ⟨rd_neg g,congrArg rdS f,rd_neg x,congrArg rdS y,rd_neg p,rd_neg q⟩

structure Fixed (b : Fees ℝ) (s : ℝ) (z : ℕ) : Prop where
  lo : fld z 0 ≤ b.z
  hi : b.z ≤ fld z 1
  al : fld z 4 ≤ b.u
  bl : fld z 5 ≤ b.v
  wl : fld z 6 ≤ s*b.halfW
  wh : s*b.halfW ≤ fld z 7

theorem wm_lo {x y z : ℕ} (h : z*unit ≤ U*unit+x*y) :
    rdS z ≤ measuredP x*measuredP y := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_add,unit_cast] at t
  unfold rdS measuredP
  field_simp [scale_pos]
  linarith only [t]
theorem wm_hi {x y z : ℕ} (h : U*unit+x*y ≤ z*unit) :
    measuredP x*measuredP y ≤ rdS z := by
  have t := Nat.cast_le (α:=ℝ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_add,unit_cast] at t
  unfold rdS measuredP
  field_simp [scale_pos]
  linarith only [t]

theorem sameW (d : Data) (m k : ℕ) (s : ℝ) :
    (jetForm d m k).halfW.v s = (1/2)*wReal d (m/2) k s := by
  simp only [jetForm,model,Jet.scale,wReal]
  cases linked d (m/2) <;> rfl

end
end T31.One.Lane.Fix
