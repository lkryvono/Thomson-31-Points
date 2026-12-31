module
public import T31.RadLower

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Finset Cert CaseGeometry
noncomputable section

theorem radial {d : Data} {Y : Config} {A : Faceted Y} (hg : Ready31 A)
    (code : Matches A d) (pt : PairTest A) (ht : topology d = true)
    (shared : SharedRadial) (h : outer d = true) : Radial A d := by
  have req (n : Pair31) (hn : n ∈ T31.Face.nonedges A) : request d n := by
    obtain ⟨lt,ne⟩ := (T31.Face.nonedge_mem A _).mp hn
    exact outer_request h lt (Bool.eq_false_iff.mpr (fun z => ne ((code _ _ lt.ne).mp z)))
  constructor
  · intro n hn rule
    have t := knot_lower hg.geo.admiss shared (pair_domain hg pt ht code hn)
      (claims_free (req n hn) rule)
    have l : independentPrice d n = weight40 d d.A (idP n) 0 := by
      unfold independentPrice idleN weight40
      rw [show Nat.ble (role d (idP n)) 1 = true from Nat.ble_eq_true_of_le rule]
      rfl
    rw [l]
    simpa only [Nat.cast_zero,zero_div,zero_mul,add_zero] using t
  intro n hn p j hj
  have t := knot_lower (j:=j) (m:=rateR d n j) hg.geo.admiss shared (pair_domain hg pt ht code hn)
    (fun i hi _ => claims_used (req n hn) p j hj i hi)
  rw [lowerAt,zero_sub,neg_mul,sub_neg_eq_add]
  exact t

theorem check_to_energy {q : B4.Pack} {Y : Config} {A : Faceted Y} (hg : Ready31 A)
    (code : HasCode A q.r.d) (pt : PairTest A) (shared : SharedRadial)
    (faces : ∀ (s : Span Y q.r.d) (b : FrameBook Y q.r.d),
      B4.start q = true → Box Y q.r.d → FaceRule q ((rates s b).cost q.r.d Y))
    (box : Box Y q.r.d) (ok : B4.check q = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y :=
  energy_bound hg code box ⟨radial hg code.graph pt (start_top ok) shared,faces⟩ ok
end
end T31.One.Lane
