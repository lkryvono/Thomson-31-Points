module
public import T31.Angles4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set
def geoCut (D : I) (w : ℕ) (a b c : SideBox) : Bool :=
   let e := Cert.gram a b c
   rootOK e D && Nat.ble e.h (Nat.add big (Nat.mul 2 unit)) &&
    Nat.ble (Nat.add (support e.h a b c) off) (Nat.add big (atN (Nat.shiftRight w 40) 64 0))

def allows (D : I) (w : ℕ) (a b c : SideBox) : Bool :=
  geoCut D w a b c || geoCut D w b c a || geoCut D w c a b ||
  geoCut D w a c b || geoCut D w c b a || geoCut D w b a c

structure GeoOK (D : I) (w : ℕ) (p q v : ℝ) : Prop where
  pos : 0 < Lane.gram p q v
  pd : big < D.l
  det : Enc D (detR p q v)
  supp : scale * slack p q v ≤ supportWord w

variable {a b c : SideBox} {p q v : ℝ} {D : I} {w : ℕ}
theorem GeoOK.cycle (g : GeoOK D w p q v) : GeoOK D w q v p := by
  have e : Lane.gram p q v = Lane.gram q v p := by unfold Lane.gram Δ;ring
  obtain ⟨h,i,j,k⟩ := g
  unfold detR at j
  rw [e] at h j
  rw [slack_cycle] at k
  exact ⟨h,i,j,k⟩

theorem GeoOK.swap (g : GeoOK D w p q v) : GeoOK D w p v q := by
  have e : Lane.gram p q v = Lane.gram p v q := by unfold Lane.gram Δ;ring
  obtain ⟨h,i,j,k⟩ := g
  unfold detR at j
  rw [e] at h j
  rw [show slack p q v = slack p v q by unfold slack; rw [e];ring] at k
  exact ⟨h,i,j,k⟩

theorem at_gram {m : ℕ} (u : m ≤ big+2*unit) (p : 0 < val m) : E ⟨m,m⟩ (val m) 2 := by
  have h := val_mono u
  rw [val_big,Nat.cast_mul,unit_cast] at h
  refine ⟨⟨le_rfl,le_rfl⟩,?_⟩
  rw [abs_of_pos p]
  exact h.trans_eq (by rw [mul_div_cancel_right₀ _ scale_pos.ne'])

theorem geoCut_ok (x : Side a p) (y : Side b q) (z : Side c v) (u : geoCut D w a b c = true) :
    GeoOK D w p q v := by
  simp only [geoCut,Bool.and_eq_true,Nat.ble_eq] at u
  obtain ⟨⟨h,s⟩,l⟩ := u
  have box := gram_box x y z
  obtain ⟨pd,pos,det⟩ := box.root h
  refine ⟨pos,pd,det,?_⟩
  have e := at_gram s (pos.trans_le box.hi)
  have f := e.add e
  have k := (((f.add f).mul (one.sub height)).sub (height.mul ((x.sq.mul y.sq).mul z.sq))).hi
  have t : slack p q v ≤ val (support (Cert.gram a b c).h a b c) := by
    apply le_trans _ k
    unfold slack
    linarith only [box.hi]
  change support (Cert.gram a b c).h a b c + off ≤ big + atN (w >>> 40) 64 0 at l
  have m := (Nat.cast_le (α:=ℝ)).mpr l
  rw [Nat.cast_add,Nat.cast_add] at m
  rw [val,le_div_iff₀ scale_pos] at t
  unfold supportWord
  linarith only [m,t]

theorem allows_ok (x : Side a p) (y : Side b q) (z : Side c v) (u : allows D w a b c = true) :
    GeoOK D w p q v := by
  simp only [allows,Bool.or_eq_true] at u
  rcases u with ((((h|h)|h)|h)|h)|h
  · exact geoCut_ok x y z h
  · exact (geoCut_ok y z x h).cycle.cycle
  · exact (geoCut_ok z x y h).cycle
  · exact (geoCut_ok x z y h).swap
  · exact (geoCut_ok z y x h).cycle.cycle.swap
  exact (geoCut_ok y x z h).cycle.swap

end
end T31.One.Lane.Fix
