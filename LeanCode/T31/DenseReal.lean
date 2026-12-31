module
public import T31.DensePaid
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Finset Cert CaseGeometry
noncomputable section

theorem dense_radial {d : Data} {Y : Config} {A : Faceted Y} (hg : Ready31 A)
    (code : Matches A d) (pt : PairTest A) (ht : topology d = true)
    (h : outerDense d = true) : Radial A d := by
  have req (n : Pair31) (hn : n ∈ T31.Face.nonedges A) : Dense.request d n := by
    obtain ⟨lt,ne⟩ := (T31.Face.nonedge_mem A _).mp hn
    exact Dense.outer_request h lt (Bool.eq_false_iff.mpr (fun z => ne ((code _ _ lt.ne).mp z)))
  constructor
  · intro n hn rule
    have t := Dense.knot_lower hg.geo.admiss Dense.checked (pair_domain hg pt ht code hn)
      (Dense.claims_free (req n hn) rule)
    have l : independentPrice d n = weight40 d d.A (idP n) 0 := by
      unfold independentPrice idleN weight40
      rw [show Nat.ble (role d (idP n)) 1 = true from Nat.ble_eq_true_of_le rule]
      rfl
    rw [l]
    simpa only [Nat.cast_zero,zero_div,zero_mul,add_zero] using t
  intro n hn p j hj
  have t := Dense.knot_lower (j:=j) (m:=Dense.rateR d n j) hg.geo.admiss Dense.checked (pair_domain hg pt ht code hn)
    (fun i hi _ => Dense.claims_used (req n hn) p j hj i hi)
  rw [lowerAt,zero_sub,neg_mul,sub_neg_eq_add]
  exact t

end
end T31.One.Lane
