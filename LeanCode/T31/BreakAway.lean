module
public import T31.BreakAt

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Filter Form Block
open scoped Topology
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {m i k j l h p : ℕ} {s L H x y u v : ℝ}

theorem no_break (w : Region d t l h) (hk : knots d = true)
    (lh : meshVal t l<meshVal t h) (a : x ∈ Ioo (0:ℝ) 1)
    (b : x ∉ times d (meshVal t l) (meshVal t h)) :
    ∃ k, l/128≤k ∧ k≤(h-1)/128 ∧ InStrip t d l h k (mixR x (meshVal t l) (meshVal t h)) ∧
     mixR x (meshVal t l) (meshVal t h) ∈ Ioo (knot d k) (knot d (k+1)) := by
  let L := meshVal t l
  let H := meshVal t h
  have c := mix_interior lh a
  obtain ⟨k,y,z,p⟩ := w.locate hk (Ioo_subset_Icc_self c)
  have f : ∀ i, i+1<d.k-1 → mixR x L H ≠ knot d (i+1) := by
    intro i hi eq
    apply b
    apply Finset.mem_image.mpr
    refine ⟨i,int_iff.mpr ⟨hi,by rw [← eq];exact c⟩,?_⟩
    unfold ph
    rw [← eq]
    exact phase_inv lh _
  have klt := z.trans_lt w.last
  refine ⟨k,y,z,p,lt_of_le_of_ne p.2.1 ?_,lt_of_le_of_ne (p.2.2.trans (to_meas (spanK hk klt).trim)) ?_⟩
  · intro eq
    rcases y.eq_or_lt with e|e
    · rw [← e] at eq;exact c.1.not_ge (eq.ge.trans w.low)
    have S : k-1+1=k := by omega
    exact f (k-1) (by omega) (by rw [S];exact eq.symm)
  rcases z.eq_or_lt with e|e
  · rw [e] at klt ⊢;exact (c.2.trans_le (w.high.trans (to_meas (spanK hk klt).trim))).ne
  exact f k (by have := w.last;omega)

theorem no_break_near (hk : knots d = true) (b : k<d.k-1) (hs : mixR x L H < 2)
    (e : mixR x L H ∈ Ioo (knot d k) (knot d (k+1))) :
    ∀ᶠ t in 𝓝 x, Regular (jetForm d m k) (mixR t L H) ∧
        fees d m (mixR t L H) = sample (jetForm d m k) (mixR t L H) := by
  have U : ContinuousAt (fun t => mixR t L H) x := (span_at L H x).1.continuousAt
  have a : ∀ᶠ z in 𝓝 x, mixR z L H ∈ Ioo (knot d k) (knot d (k+1)) :=
    U.eventually (Ioo_mem_nhds e.1 e.2)
  have st : ∀ᶠ z in 𝓝 x, mixR z L H < 2 := U.eventually (Iio_mem_nhds hs)
  filter_upwards [a,st] with z hz z2
  have p := edge_val (m:=m) hk b (Ioo_subset_Icc_self hz)
  have w : 0 ≤ knot d k := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  exact ⟨jet_regular _ _ _ (w.trans_lt hz.1) z2,p⟩

end
end T31.One.Lane.Fix
