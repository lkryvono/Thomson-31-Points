module
public import T31.Trial16

@[expose] public section
namespace T31.Trial
open Speed Lanes Axes
noncomputable section
namespace Tape
variable (d : Tape) (s : Axes.Source)
def gridOK (i n T ix : ℕ) :=
  let t := d.atId i
  Nat.blt i d.count && Nat.beq t.coord ix && Nat.beq t.n n && Nat.beq t.T T &&
    every (fun j => d.g.binds t.a j (at64 ix j) && Nat.blt (at64 ix j) d.g.size) 3

def owns (n T ix : ℕ) :=
  ∀ l<n, ∀ r ∈ d.g.piece (at64 ix 0), ∀ u ∈ d.g.piece (at64 ix 1),
    ∀ v ∈ d.g.piece (at64 ix 2), Face.P16.Domain r u v →
      (s.schema d.f d.W).proves d.f (row T l) r u v

theorem gives {i n T ix : ℕ} (h : d.Checked s) (z : d.gridOK i n T ix = true) :
    d.owns s n T ix := by
  simp only [gridOK,Nat.beq_eq,Nat.blt_eq,Bool.and_eq_true] at z
  obtain ⟨⟨⟨⟨hi,rfl⟩,rfl⟩,rfl⟩,ok⟩ := z
  have b := fun j hj => (Bool.and_eq_true _ _ |>.mp (all_true ok j hj)).1
  intro l hl r a u c v e dom
  exact sound h hi _ hl _ a _ c _ e dom
    ⟨d.g.subset (b 0 (by decide)) a,d.g.subset (b 1 (by decide)) c,d.g.subset (b 2 (by decide)) e⟩
end Tape
end
end T31.Trial
