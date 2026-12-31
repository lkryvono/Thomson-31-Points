module
public import T31.JetLayout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {ep : EP} {a : ℕ → ℕ} {n i k r p b l h v z m : ℕ} {s : ℝ}

theorem piece_mem (hk : knots d = true) (w : k<d.k-1)
    (u : s ∈ Icc (knot d k) (endVal d k)) : ∃ t, Piece d s k t := by
  obtain ⟨t,ht,eq⟩ := mix_exists u.1 (u.2.trans (to_meas (spanK hk w).trim))
  exact ⟨_,by exact ⟨(by omega),ht,eq.symm⟩⟩

theorem StripTest.fixed_at (u : StripTest d t ep m i l h v z)
    (sn : Sensor d t a) (hk : knots d = true) (L : l/128≤k) (H : k≤(h-1)/128)
    (T : InStrip t d l h k s) (C : Caps d m k (atN v 768 0) s) :
    Fixed (fees d m s) s z := by
  obtain ⟨_,b⟩ := piece_mem hk (H.trans_lt u.right_lt) T.2
  rw [sample_eq hk b]
  have pay := u.w_bounds sn hk L H T
  have E := u.six
  have Q := u.layout
  simp only [projFields,Bool.and_eq_true,Nat.ble_eq] at Q
  have ql := wm_lo Q.1.1.2
  have qh := wm_hi Q.1.2
  have pv : 0 ≤ measuredP (cutA v) := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  have ps : 0 ≤ s := le_trans (show 0≤meshVal t l from div_nonneg (Nat.cast_nonneg _) scale_pos.le) T.1.1
  have pl : measuredP (meshN t l) ≤ s := T.1.1
  have ph : s ≤ measuredP (meshN t h) := T.1.2
  have b1 := pay.1
  have b2 := pay.2
  have f : measuredP (cutA v) ≤ (jetForm d m k).halfW.v s := by rw [sameW];linarith
  have g : (jetForm d m k).halfW.v s ≤ measuredP (cutB v) := by rw [sameW];linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [E.lo];exact neg_le.mp C.lo
  · rw [E.hi];exact C.hi
  · rw [E.al];exact neg_le.mp C.al
  · rw [E.bl];exact neg_le.mp C.bl
  · exact ql.trans (mul_le_mul pl f pv ps)
  exact (mul_le_mul ph g (pv.trans f) (ps.trans ph)).trans qh

end
end T31.One.Lane.Fix
