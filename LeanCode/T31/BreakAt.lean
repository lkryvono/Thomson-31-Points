module
public import T31.BreakSum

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

theorem mix_interior (lh : L<H) (ex : x ∈ Ioo (0:ℝ) 1) :
    mixR x L H ∈ Ioo L H := by
  have a := mix_lt lh ex.1
  have b := mix_lt lh ex.2
  simp only [mixR,zero_mul,one_mul,sub_zero,sub_self,add_zero,zero_add] at a b
  exact ⟨a,b⟩
theorem inner_of (e : x ∈ times d L H) :
    x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp e
  have p := (int_iff.mp hj).2
  exact phase_mem p.1 p.2
theorem rate_pos (e : x ∈ times d L H) (hk : knots d = true) (lh : L<H) :
    0 ≤ penaltyJ d m u v L H x := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp e
  rw [at_break hk lh hj]
  exact le_max_left ..

theorem edge_val (hk : knots d = true) (b : k<d.k-1)
    (e : s ∈ Icc (knot d k) (knot d (k+1))) :
    fees d m s = sample (jetForm d m k) s := by
  obtain ⟨t,ht,eq⟩ := mix_exists e.1 e.2
  exact sample_eq hk (t:=t) ⟨by omega,ht,eq.symm⟩ _

theorem jump_of (hk : knots d = true) (lh : L<H)
    (T : ∀ s ∈ Icc L H, Triangle s u v) (e : x ∈ times d L H) :
    ∃ a b : Fees Jet, Regular a (mixR x L H) ∧ Regular b (mixR x L H) ∧
    fees d m (mixR x L H) = sample a (mixR x L H) ∧
    fees d m (mixR x L H) = sample b (mixR x L H) ∧
    (∀ᶠ t in 𝓝[<] x, fees d m (mixR t L H) = sample a (mixR t L H)) ∧
    (∀ᶠ t in 𝓝[>] x, fees d m (mixR t L H) = sample b (mixR t L H)) ∧
    changeRate a b (mixR x L H) u v ≤ penaltyJ d m u v L H x := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp e
  obtain ⟨r,I⟩ := int_iff.mp hj
  have a := T _ (Ioo_subset_Icc_self I)
  have f : mixR (ph d L H j) L H = knot d (j+1) := phase_eval lh _
  have b := knots_lt (i:=j) hk (by omega)
  have c := knots_lt (i:=j+1) hk (by omega)
  rw [f,at_break hk lh hj]
  let r0 := ph d L H j
  have U : ContinuousAt (fun t => mixR t L H) r0 := (span_at L H r0).1.continuousAt
  refine ⟨jetForm d m j,jetForm d m (j+1),jet_regular _ _ _ a.start a.stop,
    jet_regular _ _ _ a.start a.stop,edge_val hk (by omega) ⟨b.le,le_rfl⟩,
    edge_val hk r ⟨le_rfl,c.le⟩,?_,?_,le_max_right ..⟩
  · have F := U.eventually (Ioi_mem_nhds (b.trans_eq f.symm))
    filter_upwards [mem_nhdsWithin_of_mem_nhds F,self_mem_nhdsWithin] with z hz h
    exact edge_val hk (by omega) ⟨le_of_lt hz,((mix_lt lh h).trans_eq f).le⟩
  have F := U.eventually (Iio_mem_nhds (f.trans_lt c))
  filter_upwards [mem_nhdsWithin_of_mem_nhds F,self_mem_nhdsWithin] with z hz h
  exact edge_val hk r ⟨(f.symm.trans_lt (mix_lt lh h)).le,le_of_lt hz⟩

end
end T31.One.Lane.Fix
