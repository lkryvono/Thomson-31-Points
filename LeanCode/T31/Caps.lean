module
meta import T31Reader
public import T31.Labels

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
namespace Visit
variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h : Nat}
variable (f : Visit d i t v T a b l r c h)
include f

theorem correctEight (j : Nat) :
    assigned T i (size v c) (d.finish t) j=8 ↔ v.lab j=8 := by
  rw [matchEight f.sizeLe]
  constructor
  · intro q
    exact (f.atEightLabel (Nat.lt_of_lt_of_le q.1 f.sizeLe)).mp q.2
  · intro q
    have old := f.occ j (by omega)
    have small := Nat.lt_of_lt_of_le old f.real.size
    exact ⟨f.inSize.mpr (.inl old),(f.atEightLabel small).mpr q⟩

theorem capTruth (fin : Finished T v a b l r c h)
    (caps : CapInside (payload d.s i) v) (used : j<size v c)
    (unset : assigned T i (size v c) (d.finish t) j=0)
    (set : bit (d.ceiling t) i j=true) : T.deg j≤6 := by
  have p := f.inputPass fin
  have j31 := Nat.lt_of_lt_of_le used f.sizeLe
  have j32 : j<32 := by omega
  have orig := p.finish.original _ j32 ((pendingLabel p.finish.labels f.sizeLe used).mp unset)
  obtain ⟨_,unlab,_⟩ := (f.initialRem j31).mp orig
  have sm := f.nonEight j31 unlab
  rw [Edit.ceiling,andBit,orBit,cutBit,andBit,
    (Bool.eq_false_iff.trans (not_congr (atFree f.valid f.hi f.occ f.real.size f.prof
      (by decide : 4≤7) (by decide) j32)))] at set
  rcases set.1 with prior|new
  · have old : test (payload d.s i .cap6) j := ⟨j32,prior⟩
    have jn : j<v.n := Nat.lt_of_not_ge (fun ge => caps j j31 ge old)
    rcases f.valid.residual _ jn unlab with ⟨_,cap⟩|⟨no,_⟩
    · exact Nat.le_trans (f.real.bounded jn).2 (Nat.le_of_eq cap)
    · contradiction
  · have open' := f.real.openLab j31 (.inr unlab)
    by_cases q : T.deg j=7
    · rw [q] at open'
      exact False.elim (new.2 open')
    omega

theorem assignedUpper (fin : Finished T v a b l r c h)
    (caps : CapInside (payload d.s i) v) (used : j<size v c) :
    T.deg j ≤ ceilingAt (assigned T i (size v c) (d.finish t)) i (d.ceiling t) j := by
  let lab := assigned T i (size v c) (d.finish t)
  rw [ceilingAt]
  split
  next q =>
    split
    next yes => exact f.capTruth fin caps used q yes
    next no =>
      have p := f.inputPass fin
      have m := (pendingLabel p.finish.labels f.sizeLe used).mp q
      have small := Nat.lt_of_lt_of_le used f.sizeLe
      exact ((p.finish.labels.pending j (by omega)).mp m).2.1
  next q => exact Nat.le_of_eq ((truthful _ _ _ _ _ q).2.symm)

theorem noSpare (fin : Finished T v a b l r c h) (hj : j<31) (no : size v c≤j) :
    bit (d.ceiling t) i j=false := by
  rw [Edit.ceiling,Bool.eq_false_iff,Ne,andBit]
  exact fun q => (Nat.not_lt_of_ge no) ((((f.inputPass fin).finish.labels.pending j (by omega)).mp q.2).1)
end Visit
end T31.Search.Packed
