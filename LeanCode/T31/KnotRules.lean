module
public import T31.KnotDone
public import T31.RawGate

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
variable {q : B4.Pack} {n i k : ℕ} {a : ℕ → ℕ} {f : Cert.Face} {x : B4.Extra}
def jumpScore (q : B4.Pack) (n i : ℕ) (f : Cert.Face) :=
  testKs q.r.d q.r.t f.ep n i
def pins (d : Data) (t : Tables) :=
  every (fun k => pinK (t.mesh ((k+1)*128) >>> 80)) (d.k-1-1)

theorem Running.delta (u : Running q n f x a) (e : pins q.r.d q.r.t = true)
    (j : ∀ i, i<3 → jumpScore q n i f = true) : Spikes q n f := by
  intro i hi k hk
  have b : k<q.r.d.k-1-1 := by omega
  have h := forall_ok (j i hi) k b
  have B := forall_ok e k b
  obtain ⟨z,t⟩ := Bool.and_eq_true_iff.mp B
  exact score_bound h (pinK_ok (Nat.le_of_ble_eq_true z)) (pinK_ok (Nat.le_of_ble_eq_true t))
    (u.sn.knot u.hk hk) (agreeK u.hk hk _)

end
end T31.One.Lane.Fix
