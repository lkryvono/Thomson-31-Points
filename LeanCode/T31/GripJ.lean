module
public import T31.GripD
public import T31.DeckD

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def rateM (l h s : ℕ) := 2^46*((s-l)*(h-s))
def rateN (l h : ℕ) := (h-l)*unit*unit
def clipPos (x : I) := I.mk (maxN x.l big) (maxN x.h big)
def clipNeg (x : I) := I.mk (minN x.l big) (minN x.h big)
def checkJump (f : Row) (k l h s : ℕ) (cs tj tk D : I) :=
  let m := rateM l h s
  let d := rateN l h
  oneE4 m d f k && enc4 m d f (k+2) (clipPos cs) && enc4 m d f (k+4) (clipNeg cs) &&
     enc4 m d f (k+6) tj && enc4 m d f (k+8) tk && enc4 m d f (k+10) D
def checkKnots (d : Data) (f : Row) (a b c : SideBox) (D : I) :=
  every (fun j => bindN (big+at40 d.kn (j+1)) fun s =>
    Nat.ble s a.r.l || Nat.ble a.r.h s ||
      checkJump f (41+12*j) a.r.l a.r.h s (cosI a b c) b.t c.t D) (d.k-1-1)
variable {r u v : ℝ} {a b c : SideBox} {D g : I} {d : Data} {f : Row} {l h s : ℕ}
theorem clipPos_ok (x : Enc g r) : Enc (clipPos g) (max r 0) := by
  have E : val big=0 := by simp [val]
  simp only [clipPos,max_val]
  apply enc2 <;> rw [val_mono.map_max,E]
  · exact max_le_max x.lo le_rfl
  exact max_le_max x.hi le_rfl
theorem clipNeg_ok (x : Enc g r) : Enc (clipNeg g) (min r 0) := by
  have E : val big=0 := by simp [val]
  simp only [clipNeg,min_val]
  apply enc2 <;> rw [val_mono.map_min,E]
  · exact min_le_min x.lo le_rfl
  exact min_le_min x.hi le_rfl

theorem jump_units (b : l<s) (c : s<h) :
    Units4 (rateM l h s) (rateN l h) (tax (val l) (val h) (val s)) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt (b.trans c)) (by decide)) (by decide),?_⟩
  have E := (sub_pos.mpr (Nat.cast_lt (α:=ℝ) |>.mpr (b.trans c))).ne'
  simp only [tax,val,quo4,rateM,rateN,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub b.le,
    Nat.cast_sub c.le,Nat.cast_sub (b.trans c).le,unit_cast,← sub_div,sub_sub_sub_cancel_right]
  field_simp [scale_pos.ne',E]
  <;> ring

theorem val_lt {a b : ℕ} : val a<val b ↔ a<b := by
  rw [val,val,div_lt_div_iff_of_pos_right scale_pos,sub_lt_sub_iff_right,Nat.cast_lt]

theorem FieldBox.kink (p : FieldBox a b c g D r u v) (w : Invs a b c r u v)
    (t : checkKnots d f a b c D = true)
    (j : ℕ) (k : j ∈ interior d (val a.r.l) (val a.r.h)) (eq : r=knot d (j+1)) :
    Kink f (41+12*j) r u v (tax (val a.r.l) (val a.r.h) r) := by
  obtain ⟨b0,h0⟩ := int_iff.mp k
  let s := big+at40 d.kn (j+1)
  have et : knot d (j+1) = val s := (val_big _).symm
  rw [et] at h0
  have lo := val_lt.mp h0.1
  have hi := val_lt.mp h0.2
  have H := unbind (forall_ok t j (show j<d.k-1-1 by omega))
  simp only [Bool.or_eq_true,Nat.ble_eq] at H
  have E := H.resolve_left (not_or.mpr ⟨lo.not_ge,hi.not_ge⟩)
  simp only [checkJump,Bool.and_eq_true] at E
  obtain ⟨⟨⟨⟨⟨e0,e1⟩,e2⟩,e3⟩,e4⟩,e5⟩ := E
  have U := jump_units lo hi
  rw [← et,← eq] at U
  have Q := (p.derivs w).cos
  exact ⟨U.one e0,U.enc e1 (clipPos_ok Q),U.enc e2 (clipNeg_ok Q),U.enc e3 p.y.dot.toEnc,
    U.enc e4 p.z.dot.toEnc,U.enc e5 p.root.toEnc⟩

end
end T31.One.Lane.Fix
