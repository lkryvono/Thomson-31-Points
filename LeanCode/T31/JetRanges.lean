module
public import T31.JetFixed

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {ep : EP} {a : ℕ → ℕ} {n i j k r p b l h v z m : ℕ} {s : ℝ}

structure Region (d : Data) (t : Tables) (l h : ℕ) : Prop where
  length : l<h
  last : (h-1)/128<d.k-1
  low : knot d (l/128) ≤ meshVal t l
  high : meshVal t h ≤ endVal d ((h-1)/128)
  strictLo : meshVal t l < endVal d (l/128)
  strictHi : knot d ((h-1)/128) < meshVal t h

theorem SpanK.before (w : SpanK d k) (p : i<j) :
    nodeR4 d k i < nodeR4 d k j := by
  induction j, p using Nat.le_induction with
  | base => exact (w.delta i).1
  | succ k _ ih => exact ih.trans (w.delta k).1

theorem StripTest.region (u : StripTest d t ep m i l h v z)
    (sn : Sensor d t a) (hk : knots d = true) : Region d t l h := by
  have P := u.length
  have Q := u.le.trans_lt u.right_lt
  let L := l/128
  let H := (h-1)/128
  have A := spanK hk Q
  have B := spanK hk u.right_lt
  have low := sn.pin hk Q (i:=l) (by omega) (by omega)
  have high := sn.pin hk u.right_lt (i:=h) (by omega) (by omega)
  refine ⟨P,u.right_lt,to_meas low.1.lo,to_meas high.2,?_,?_⟩
  · have x := (sn.atNode Q (j:=l-L*128) (by unfold L;omega)).adr
    rw [show l/128*128+(l-L*128)=l by unfold L;omega] at x
    have e := A.before (show l-L*128<128 by unfold L;omega)
    rw [← x,A.last_eq] at e
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr e) scale_pos
  have x := (sn.atNode u.right_lt (j:=h-H*128) (by unfold H;omega)).adr
  rw [show (h-1)/128*128+(h-H*128)=h by unfold H;omega] at x
  have e := B.before (show 0<h-H*128 by unfold H;omega)
  rw [← x] at e
  simp only [nodeR4,mul_zero,Nat.zero_div,add_zero] at e
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr e) scale_pos

theorem Region.locate (u : Region d t l h) (hk : knots d = true)
    (w : s ∈ Icc (meshVal t l) (meshVal t h)) :
    ∃ k, l/128≤ k ∧ k≤(h-1)/128 ∧ InStrip t d l h k s := by
  have b := u.last
  have e : l/128≤(h-1)/128 := by have := u.length;omega
  suffices w0 : ∀ i, l/128≤ i → i≤(h-1)/128 → s≤endVal d i →
      ∃ k, l/128≤ k ∧ k≤(h-1)/128 ∧ InStrip t d l h k s from
      w0 _ e le_rfl (w.2.trans u.high)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun m y => ⟨_,le_rfl,m,w,u.low.trans w.1,y⟩
  | succ j _ ih =>
    intro m y
    rcases le_total s (endVal d j) with a|a
    · exact ih (by omega) a
    rw [middle_end hk (by omega)] at a
    exact ⟨_,by omega,m,w,a,y⟩

end
end T31.One.Lane.Fix
