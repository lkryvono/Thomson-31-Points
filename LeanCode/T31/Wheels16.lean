module
public import T31.Trial16
public import T31.Points16

@[expose] public section
namespace T31.Trial
open Speed Lanes
noncomputable section

/-- Deduplicate ordered corners including all node fields and the entire
stored vertex. No assumption about global uniqueness of the table. -/
structure Points where
  cache : PointCache
  pointers : ℕ → ℕ
namespace Points
variable (p : Points) (d : Tape)
def check (i : ℕ) := (p.cache.point i).ok
def refs (i : ℕ) :=
  let t := d.atId i
  t.reject || p.cache.uses t.a.N t.a.V (p.pointers i)

theorem geometry (v : All p.check 0 p.cache.size) (r : All (p.refs d) 0 d.count) :
    All d.geometry 0 d.count := by
  apply ofAll
  intro i hi
  rw [Nat.zero_add]
  have z := r.get i (Nat.zero_le _) (by simpa using hi)
  simp only [refs,Bool.or_eq_true] at z
  rw [Tape.geometry,Bool.or_eq_true]
  apply Or.imp_right _ z
  apply p.cache.reuse
  apply ofAll
  exact fun j hj => v.get j (Nat.zero_le _) (by simpa using hj)
end Points
end
end T31.Trial
