module
meta import T31Reader
public import T31.CloseLabel

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
namespace Visit
variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h g : Nat}
variable (f : Visit d i t v T a b l r c h)
include f

theorem labelHigh (lo : 4≤g) (hg : g≤7) : bit ((d.init t).lab g) i 31=false := by
  have sm : Small d.w (d.closure t g) :=
    lowCut (lowAnd (lowCut f.unknownLow _) _) _
  change bit (d.initial t g) i 31=false
  rw [Edit.initial,Bool.eq_false_iff,Ne,orBit,atLabel f.valid (by decide) lo hg,smallBit sm f.hi]
  have := f.real.size
  rintro (eq|e)
  · have := f.occ 31 (by omega)
    omega
  · contradiction

theorem marked (fin : Finished T v a b l r c h) : Marked T i (size v c) (d.init t) := by
  constructor
  · intro g lo hg j hj b
    by_cases q : j<31
    · rcases (f.initialAt fin q lo hg).mp b with lab|⟨⟨used,_⟩,_,eq⟩
      · have ne : v.lab j≠0 := by omega
        have old := f.occ j ne
        exact ⟨f.inSize.mpr (.inl old),(f.real.exactLab old ne).symm.trans lab⟩
      · exact ⟨used,eq⟩
    rw [show j=31 by omega,f.labelHigh lo hg] at b
    contradiction
  · intro j hj
    by_cases q : j<31
    · rw [f.initialRem q]
      have lo := (T.degrees _ q).1
      constructor
      · rintro ⟨used,no,op⟩
        have hg := f.nonEight q no
        refine ⟨used,hg,Bool.eq_false_iff.mpr (fun k => ?_)⟩
        rcases (f.initialAt fin q lo hg).mp k with eq|⟨_,bad,_⟩
        · omega
        · exact bad op
      · rintro ⟨used,hg,none⟩
        have unset : v.lab j=0 := by
          by_cases lab : v.lab j=0
          · exact lab
          · have e := f.real.exactLab (f.occ j lab) lab
            exact False.elim (Bool.eq_false_iff.mp none ((f.initialAt fin q lo hg).mpr (.inl e)))
        refine ⟨used,unset,?_⟩
        by_cases op : Remains v a b l r c h j
        · exact op
        · exact False.elim (Bool.eq_false_iff.mp none
            ((f.initialAt fin q lo hg).mpr (.inr ⟨⟨used,unset⟩,op,rfl⟩)))
    · have low : Small d.w (d.init t).rem := lowCut f.unknownLow _
      have bound := f.sizeLe
      rw [show j=31 by omega,smallBit low f.hi]
      simp [Nat.not_lt_of_ge bound]

theorem noLabelFail (fin : Finished T v a b l r c h) (hj : j<31) :
    bit (cut (d.known t) (d.L8 t ||| d.opened ||| agg 4 (fun k => d.L (k+4) &&& d.D2 (k+4)))) i j=false := by
  rw [Bool.eq_false_iff,Ne,cutBit,f.knownAt hj]
  rintro ⟨known,none⟩
  apply Bool.eq_false_iff.mp none
  have old := f.occ _ known
  have used := f.inSize.mpr (.inl old)
  have lab := f.real.exactLab old known
  have bounds := T.degrees _ hj
  rw [orBit,orBit,atEight f.valid f.prof f.hi (by omega),
    f.toFrame.openExact f.small f.hc f.picked hj,aggBit (by decide)]
  by_cases q : v.lab j=8
  · exact .inl (.inl q)
  by_cases op : Remains v a b l r c h j
  · exact .inl (.inr op)
  refine .inr ⟨v.lab j-4,by omega,?_⟩
  rw [andBit,atLabel f.valid (by omega) (by omega) (by omega),
    f.finalD used _ (by omega) (by omega),fin _ used op]
  omega

theorem clearFirst (fin : Finished T v a b l r c h) (hj : j<31) :
    bit (d.firstBad t) i j=false := by
  obtain ⟨p,q⟩ := f.noOverflow hj
  have pairs := f.noPairs (show j<32 by omega)
  have cost := f.noLabelFail fin hj
  rw [Edit.firstBad,Bool.eq_false_iff,Ne,orBit,orBit,orBit,orBit,p,q,pairs,cost,cutBit,f.closedAt hj]
  rintro ((((x|x)|x)|x)|⟨⟨⟨used,_⟩,op⟩,no⟩)
  all_goals try contradiction
  exact Bool.eq_false_iff.mp no ((f.finalD used 4 (by decide) (by decide)).mpr
    ((fin _ used op).symm ▸ (T.degrees _ hj).1))

theorem inputPass (fin : Finished T v a b l r c h) : InputPass d t T i (size v c) :=
  ⟨f.hi,f.sizeLe,f.proper.profile,f.marked fin,fun _ used _ lo hi h =>
    Nat.le_trans ((f.finalD used _ (by omega) hi).mp h) (f.upper used),
    fun _ hj => f.clearFirst fin hj⟩

end Visit
end T31.Search.Packed
