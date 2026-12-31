module
public import T31.JetProj

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Block
set_option maxRecDepth 8192
variable {q : B4.Pack} {n i j k l h v z : ℕ} {a : ℕ → ℕ} {s : ℝ} {f : Cert.Face} {x : B4.Extra}
theorem StripTest.caps (u : StripTest q.r.d q.r.t f.ep (dir q.r.d n i) i l h v z)
    (top : topology q.r.d = true) (sn : Sensor q.r.d q.r.t a) (hn : n<58) (hi : i<3)
    (st : B4.start q = true) (pt : B4.part q n f x = true)
    (b : l/128≤k) (c : k≤(h-1)/128)
    (r : s ∈ Icc (knot q.r.d k) (endVal q.r.d k)) :
    Caps q.r.d (dir q.r.d n i) k (atN v 768 0) s := by
  have hk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp st).1).2
  have j : k<q.r.d.k-1 := by have := u.last;have := u.length;omega
  have H := sn.tab (spanK hk j) r top (dir_lt top hn hi) st
  have w := (u.above k b c).1
  rw [slice_eq pt hi j] at w
  exact H.1.raise (fun i a => within_ok u.good H.2 w (get_lt ..) (get_lt ..) a)

theorem StripTest.le {d : Data} {t : Tables} {ep : EP} {m : ℕ}
    (u : StripTest d t ep m i l h v z) : l/128 ≤ (h-1)/128 := by have := u.length;omega

def ptW (d : Data) (n i : ℕ) := at40 d.w (n*d.k+i)
def wReal (d : Data) (n i : ℕ) (s : ℝ) := (arc d i (rawW d d.w n)).v s
theorem realW {d : Data} {n i p b : ℕ} (a : band d n p b i) :
    weight40 d d.w n i ∈ Icc (2*measuredP p) (2*measuredP b) := by
  have l := Nat.cast_le (α:=ℝ) |>.mpr a.1
  have h := Nat.cast_le (α:=ℝ) |>.mpr a.2
  rw [Nat.cast_mul,Nat.cast_ofNat] at l h
  unfold weight40 measuredP
  rw [← mul_div_assoc,← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right l scale_pos.le,div_le_div_of_nonneg_right h scale_pos.le⟩

end
end T31.One.Lane.Fix
