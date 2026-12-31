module
public import T31.PoolProof
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
namespace T31.One.Lane.Fix
open Cert Pool5 T31.CaseGeometry
noncomputable section
/-- Rewrite any smooth table proof using only the two knot fields and the mesh and span functions. -/
theorem wave_on {d e : Data} {t s : Tables} {a : ℕ → ℕ}
    (k : d.k = e.k) (kn : d.kn = e.kn) (m : t.mesh = s.mesh) (u : t.span = s.span)
    (h : Wave.batch d t a 0 (d.k-1) = true) : Wave.batch e s a 0 (e.k-1) = true := by
  simp only [Wave.batch,Wave.strip,Wave.endR,Wave.col,geometry,k,kn,m,u] at h ⊢
  exact h
def plain (q : B4.Pack) (a : ℕ → ℕ) :=
  Nat.beq q.r.d.mu 0 && Nat.beq q.r.d.m 0 && packedOK q a
theorem plain_bound {q : B4.Pack} {a : ℕ → ℕ} {Y : Config} {A : Faceted Y}
    (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (box : Box Y q.r.d) (ok : plain q a = true) : 385.530838064 < energy Y := by
  simp only [plain,Bool.and_eq_true,Nat.beq_eq] at ok
  have E := packed_bound hg code pt box ok.2
  rw [ok.1.1,Nat.cast_zero,zero_div,zero_mul,sub_zero] at E
  exact E
end
end T31.One.Lane.Fix
