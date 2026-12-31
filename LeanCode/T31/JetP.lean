module
public import T31.WaveP
public import T31.JetMain

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Z
variable {d : Data} {t : Tables} {k i j : ℕ} {a : ℕ → ℕ} {r : ℝ}

theorem Sensor.jet_ok (u : Sensor d t a) (s : SpanK d k)
    (v : r ∈ Icc (knot d k) (endVal d k)) (dr : ℕ) :
    GoodJet (getE d dr k (at40 (t.span k) 0) (geometry d (k+1)) (t.span k >>> 80)) (model d dr k) r := by
  have p : k<d.k-1 := by have := s.last;omega
  obtain ⟨eq,_,iv⟩ := u.ending p
  have l : measuredP (at40 (t.span k) 0) ≤ r := by rw [eq];exact v.1
  have f := (u.atNode p (show 0≤128 by decide)).loc.pos
  have g := (u.atNode p (show 0≤128 by decide)).adr
  rw [g] at f
  simp only [nodeR4,mul_zero,Nat.zero_div,add_zero] at f
  have q : 0< at40 (t.span k) 0 := by rwa [eq]
  have z := inv_ok l v.2 q (u.inside s v) iv
  apply getE_good _ _ _ _ _ _ _ z
  exact ⟨s.width.trans s.trim,eq.ge,eq.trans_le (le_trans (Nat.le_add_left _ _) s.width),s.trim,l,v.2⟩

theorem Sensor.invCube (u : Sensor d t a) (s : SpanK d k)
    (v : r ∈ Icc (knot d k) (endVal d k)) :
    1/r^3 ≤ measuredP (at40 (t.span k) 1) := by
  have p : k<d.k-1 := by have := s.last;omega
  have z := u.ending p
  have f := (u.atNode p (show 0≤128 by decide)).loc.pos
  rw [(u.atNode p (show 0≤128 by decide)).adr] at f
  simp only [nodeR4,mul_zero,Nat.zero_div,add_zero] at f
  have y : 0 < knot d k := div_pos (Nat.cast_pos.mpr f) scale_pos
  apply le_trans (one_div_le_one_div_of_le (pow_pos y 3) (pow_le_pow_left₀ y.le v.1 3))
  have b := (Nat.cast_le (α:=ℝ)).mpr z.2.1
  simp only [Nat.cast_mul,Nat.cast_pow,unit_cast] at b
  have pos := Nat.cast_pos (α:=ℝ) |>.mpr f
  unfold knot measuredP
  field_simp [scale_pos]
  linarith only [b]

theorem Sensor.direct_upper (u : Sensor d t a) (s : SpanK d k)
    (v : r ∈ Icc (knot d k) (endVal d k)) (top : topology d = true)
    (hdr : i<174) :
    (direct d (i/2)).dd r ≤ measuredP (at40 (t.span k) 1) +
       val (harmonic (coeff d i) (t.span k)) := by
  have p : k<d.k-1 := by have := s.last;omega
  rw [direct_dd]
  exact add_le_add (u.invCube s v) (harmonic_upper top hdr
    (u.atNode p (show 0≤128 by decide)).poly.ps _ (fun _ hi => u.smoothP s v hi))

end
end T31.One.Lane.Fix
