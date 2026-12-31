module
public import T31.WaveMesh
public import T31.SpinSet
public import T31.Skip4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Fix CaseGeometry
def packetOK (q : B4.Pack) (a : ℕ → ℕ) :=
  readOK q && Wave.batch q.r.d q.r.t a 0 (q.r.d.k-1) && every (checkSpot q.r.t q.pg) q.pg.g.n

variable {q : B4.Pack} {Y : Config} {A : Faceted Y} {a : ℕ → ℕ}
theorem terms_sound (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (box : Box Y q.r.d) (t : RowTable q) (ok : readOK q = true) (sn : Sensor q.r.d q.r.t a)
    (geo : SpotGeo q.r.t q.pg) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y := by
  have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have st := (Bool.and_eq_true_iff.mp b).1
  have k := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp st).1).2
  exact read_sound hg code pt box geo (sn.node (start_top b) k) t.ok ok

theorem packet_sound (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (box : Box Y q.r.d) (t : RowTable q) (ok : packetOK q a = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y := by
  obtain ⟨v,p⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,k⟩ := Bool.and_eq_true_iff.mp v
  exact terms_sound (a:=a) hg code pt box t b k (Taken.start p).spots

end
end T31.One.Lane
