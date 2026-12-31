module
meta import T31Reader
public import T31.Card

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

def child (d : Edit) (i : Nat) (t : Tables31) (v : View) (T : Target)
    (a b l r c h m : Nat) : View :=
  let lab := assigned T i (size v c) (d.finish t)
  addView t v a b l r c h (Arc m i) lab (ceilingAt lab i (d.ceiling t))

variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h m x y : Nat}
namespace Visit
variable (f : Visit d i t v T a b l r c h)
include f

theorem postDom (p : putDart v a b c x y) : x<size v c ∧ y<size v c := by
  have ha := f.ha
  have hb := f.hb
  unfold size
  rcases p with old|q|q|q
  · have := f.real.dom old
    omega
  all_goals omega

theorem postEdge (p : putDart v a b c x y) : T.adj x y := by
  rcases p with old|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f.real.edge old
  · exact T.sym (f.real.edge f.co.base)
  · exact f.co.bc
  · exact T.sym f.co.ac

theorem postSub (x y : Nat) (p : afterAdj v a b c x y) : T.adj x y :=
  p.elim f.postEdge (fun q => T.sym (f.postEdge q))

theorem postUsed (x : Nat) : x<size v c ↔ ∃ j, afterAdj v a b c x j := by
  constructor
  · intro hx
    rcases f.inSize.mp hx with old|rfl
    · obtain ⟨j,q⟩ := (f.valid.used x).mp old
      exact ⟨j,q.elim (fun p => .inl (.inl p)) (fun p => .inr (.inl p))⟩
    · exact ⟨a,.inl (.inr (.inr (.inr ⟨rfl,rfl⟩)))⟩
  · rintro ⟨j,q|q⟩
    · exact (f.postDom q).1
    · exact (f.postDom q).2

theorem postProper (et : ExactTarget T) (fin : Finished T v a b l r c h)
    (caps : CapInside (payload d.s i) v) :
    Proper T t (child d i t v T a b l r c h m) := by
  have nt := f.sizeLe
  have trust := truthful T i (size v c) (d.finish t)
  refine ⟨⟨nt,fun p => f.postDom p,fun p => f.postEdge p,fun {_} _ nz => (trust _ nz).2,
    fun {_} hx q => pendingQuota f.proper.profile trust nt hx q,
    fun {_} hx => ⟨f.upper hx,f.assignedUpper fin caps hx⟩,?_,?_⟩,
    fun _ nz => (trust _ nz).1,f.proper.profile,f.proper.irreflexive,?_⟩
  · intro x y hx eq no
    exact (f.made hx).missing1 (et x (Nat.lt_of_lt_of_le hx nt)) (f.postSub x) eq no
  · intro x y z hx ne eq er no np
    exact (f.made hx).missing2 (et x (Nat.lt_of_lt_of_le hx nt)) (f.postSub x) ne eq er no np
  · intro j _
    change 2≤drawn v a b l r c j
    have := f.twoLe (j:=j)
    unfold drawn once
    omega

end Visit
end T31.Search.Packed
