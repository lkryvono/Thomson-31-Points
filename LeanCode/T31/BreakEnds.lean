module
public import T31.BreakAway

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

theorem Region.local_end (w : Region d t l h) (hk : knots d = true)
    (lh : meshVal t l<meshVal t h) (e : x=0 ∨ x=1) :
    ∃ k, k<d.k-1 ∧ ∀ᶠ z in 𝓝[Icc (0:ℝ) 1] x,
      mixR z (meshVal t l) (meshVal t h) ∈ Icc (knot d k) (knot d (k+1)) := by
  let L := meshVal t l
  let H := meshVal t h
  have U : ContinuousAt (fun t => mixR t L H) x := (span_at L H x).1.continuousAt
  have A := w.last
  have B : l/128<d.k-1 := by have := w.length;omega
  rcases e with rfl|rfl
  · have V : mixR 0 L H < knot d (l/128+1) := by
      rw [mixR,sub_zero,one_mul,zero_mul,add_zero]
      exact w.strictLo.trans_le (to_meas (spanK hk B).trim)
    have E : ∀ᶠ z in 𝓝 (0:ℝ), mixR z L H < knot d (l/128+1) := U.eventually (Iio_mem_nhds V)
    refine ⟨_,B,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds E,self_mem_nhdsWithin] with z hz h
    exact ⟨w.low.trans (mix_in lh.le h).1,le_of_lt hz⟩
  have V : knot d ((h-1)/128) < mixR 1 L H := by
    rw [mixR,sub_self,zero_mul,one_mul,zero_add]
    exact w.strictHi
  have E : ∀ᶠ z in 𝓝 (1:ℝ), knot d ((h-1)/128) < mixR z L H := U.eventually (Ioi_mem_nhds V)
  refine ⟨_,A,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds E,self_mem_nhdsWithin] with z hz hb
  exact ⟨le_of_lt hz,(mix_in lh.le hb).2.trans (w.high.trans (to_meas (spanK hk A).trim))⟩

theorem Region.cont (w : Region d t l h) (hk : knots d = true)
    (lh : meshVal t l<meshVal t h) (T : ∀ s ∈ Icc (meshVal t l) (meshVal t h), Triangle s u v)
    (b c : Fees ℝ) (i j k : ℕ) (e : x=0 ∨ x=1) :
    ContinuousWithinAt (fun z => billLine (fees d m) b c i j k u v (mixR z (meshVal t l) (meshVal t h)))
      (Icc 0 1) x := by
  obtain ⟨n,f,N⟩ := w.local_end hk lh e
  have ax : x ∈ Icc (0:ℝ) 1 := by rcases e with rfl|rfl <;> simp
  have r := T _ (mix_in lh.le ax)
  let g := combined (jetForm d m n) b c i j k u v
  have a : ContinuousAt (fun z => g.v (mixR z (meshVal t l) (meshVal t h))) x :=
    (((combined_at b c i j k (jet_regular d m n r.start r.stop) r).1.comp x
      (span_at (meshVal t l) (meshVal t h) x).1)).continuousAt
  refine a.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [N] with z hz
    unfold g billLine;rw [combined_value,edge_val hk f hz]
  unfold g billLine
  rw [combined_value,edge_val hk f (N.self_of_nhdsWithin ax)]

end
end T31.One.Lane.Fix
