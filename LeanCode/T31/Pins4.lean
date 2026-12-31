module
public import T31.SpotPrice
public import T31.FixSquare
public import T31.Harmonic4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

theorem val_unb (n : ℕ) : val (unb n) = rdS n := by
  have p : U<big := by decide +kernel
  change ((↑(big+n-U:ℕ):ℝ)-big)/scale = ((n:ℝ)-U)/scale
  rw [Nat.cast_sub (p.le.trans (Nat.le_add_right ..)),Nat.cast_add,add_sub_assoc,add_sub_cancel_left]

theorem unb_val {n t : ℕ} (a : unb n ≤ t) : rdS n ≤ val t := by
  rw [← val_unb];exact val_mono a

theorem unb_sum {n t u w h : ℕ} (a : unb n ≤ w+t+u-h) :
    rdS n ≤ measuredP w - val h + val t + val u := by
  have z : U<big := by decide +kernel
  have p : unb n = big+n-U := rfl
  have e : unb n + h ≤ w+t+u := by omega
  have b := Nat.cast_le (α:=ℝ) |>.mpr e
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add] at b
  rw [← val_unb]
  unfold measuredP val
  field_simp [scale_pos]
  linarith only [b]

structure NodeCheck (t : Exp) (p x y : ℕ) : Prop where
  offset : rdS (at56 p 0) ≤ measuredP x - val y + val t.B.x.l + val t.C.x.l
  low : measuredP (at56 p 1) ≤ val t.w.x.l
  high : val t.w.x.h ≤ measuredP (at56 p 2)
  u : rdS (at56 p 3) ≤ val t.a.x.l
  v : rdS (at56 p 4) ≤ val t.b.x.l
  z : rdS (at56 p 5) ≤ val t.z.x.l

theorem decode_node {d : Data} {dr c l g p : ℕ} (h : node d dr c l g p = true) :
    NodeCheck (getE d dr l (at40 g 0) (at40 g 0) (g >>> 80)) p (at40 g 1) (harmonic c g) := by
  simp only [node,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,e⟩,t⟩,u⟩,v⟩ := h
  refine ⟨unb_sum a,?_,?_,unb_val t,unb_val u,unb_val v⟩
  · rw [measuredP,← val_big];exact val_mono b
  rw [measuredP,← val_big];exact val_mono e

end
end T31.One.Lane.Fix
