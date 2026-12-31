module
public import T31.Combine16

@[expose] public section
namespace T31.Lanes
open Speed
set_option maxRecDepth 8192
noncomputable section

/-- A point can be shared across adjacent or nested groups only when
the complete ordered inputs and the stored witness agree. -/
structure CornerKey where
  x : ℕ
  y : ℕ
  z : ℕ
  v : ℕ

namespace CornerKey
def read (N V i : ℕ) := mk (pos N 0 (tier i)) (pos N 1 (mid i)) (pos N 2 (top i)) (pt V i)
def ok (k : CornerKey) := roomWord k.v && Fix.checkV k.x k.y k.z k.v
def same (k a : CornerKey) :=
  Nat.beq k.x a.x && Nat.beq k.y a.y && Nat.beq k.z a.z && Nat.beq k.v a.v
theorem agree {k a : CornerKey} (h : k.same a = true) : k = a := by
  simp only [same,Bool.and_eq_true,Nat.beq_eq] at h
  cases k; cases a
  simp only [CornerKey.mk.injEq]
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩
end CornerKey

structure PointCache where
  size : ℕ
  point : ℕ → CornerKey
namespace PointCache
variable (d : PointCache) (N V I : ℕ)
def checked := every (fun i => (d.point i).ok) d.size
def uses := every (fun i => Nat.blt (at64 I i) d.size &&
  (CornerKey.read N V i).same (d.point (at64 I i))) 27

theorem reuse (h : d.checked = true) (u : d.uses N V I = true) : vAll N V = true := by
  apply ofAll
  intro i hi
  have v := all_true u _ hi
  rw [Bool.and_eq_true,Nat.blt_eq] at v
  change (CornerKey.read N V i).ok = true
  rw [CornerKey.agree v.2]
  exact all_true h _ v.1
end PointCache
end
end T31.Lanes
