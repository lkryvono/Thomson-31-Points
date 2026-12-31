module
meta import T31Reader
public import T31.Upper

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

def Finished (T : Target) (v : View) (a b l r c h : Nat) :=
  ∀ j, j<size v c → ¬ Remains v a b l r c h j → drawn v a b l r c j=T.deg j

namespace Visit
variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h g : Nat}
variable (f : Visit d i t v T a b l r c h)
include f

theorem unknownLow : Small d.w (d.unknown t) :=
  lowOr (lowCut (smallUsed (d:=d) f.small) _) (lowAndR _ f.smallC)

theorem unknownAt (hj : j<31) :
    bit (d.unknown t) i j=true ↔ j<size v c ∧ v.lab j=0 := by
  have j32 : j<32 := by omega
  rw [Edit.unknown,orBit,andBit,f.fresh j32,f.picked _ j32,f.inSize]
  by_cases old : j<v.n
  · rw [f.toValid.unknown old]
    omega
  · have no : bit (d.missing t) i j≠true :=
      fun q => old ((atUsed f.valid f.hi hj).mp ((cutBit _ _ _ _).mp q).1)
    have unset : v.lab j=0 := by
      by_cases q : v.lab j=0
      · exact q
      · exact False.elim (old (f.occ j q))
    have := f.limitC
    constructor
    · rintro (q|⟨eq,rfl⟩)
      · contradiction
      · exact ⟨.inr rfl,unset⟩
    · rintro ⟨(bad|e),_⟩
      · contradiction
      · exact .inr ⟨by omega,e⟩

theorem closedAt (hj : j<31) : bit (d.closed t) i j=true ↔
    (j<size v c ∧ v.lab j=0) ∧ ¬ Remains v a b l r c h j := by
  rw [Edit.closed,cutBit,f.unknownAt hj,Bool.eq_false_iff,Ne,
      f.toFrame.openExact f.small f.hc f.picked hj]

theorem knownAt (hj : j<31) : bit (d.known t) i j=true ↔ v.lab j≠0 := by
  by_cases old : j<v.n
  · have q := f.toValid.unknown old
    rw [Edit.missing,cutBit,atUsed f.valid f.hi hj,and_iff_right old] at q
    exact Iff.trans (by simp) (not_congr q)
  have no : v.lab j=0 := by
    by_cases q : v.lab j=0
    · exact q
    · exact False.elim (old (f.occ j q))
  have j32 : j<32 := by omega
  rw [Edit.known,orBit,aggBit (by decide),atEight f.valid f.prof f.hi j32,no]
  constructor
  · rintro (⟨k,hk,h⟩|h)
    · have eq := (atLabel f.valid j32 (show 4≤k+4 by omega) (by omega)).mp h
      omega
    · omega
  · omega

theorem nonEight (hj : j<31) (no : v.lab j=0) : T.deg j≤7 := by
  have := f.atEightLabel hj
  have := (T.degrees _ hj).2
  omega

theorem closureAt (fin : Finished T v a b l r c h) (hj : j<31) (lo : 4≤g) (hg : g≤7) :
    bit (d.closure t g) i j=true ↔ bit (d.closed t) i j=true ∧ T.deg j=g := by
  rw [Edit.closure,cutBit,andBit]
  by_cases closed : bit (d.closed t) i j=true
  · obtain ⟨⟨used,unset⟩,stop⟩ := (f.closedAt hj).mp closed
    have eq := fin _ used stop
    have small := f.nonEight hj unset
    rw [f.finalD used g (by omega) hg,eq]
    by_cases q : g<7
    · rw [if_pos q,Bool.eq_false_iff,Ne,f.finalD used _ (by omega) (by omega),eq]
      simp only [closed,true_and]
      omega
    · rw [if_neg q,show bit 0 i j=false from Nat.zero_testBit _]
      simp only [and_true,closed,true_and]
      omega
  · simp [closed]

theorem initialAt (fin : Finished T v a b l r c h) (hj : j<31) (lo : 4≤g) (hg : g≤7) :
    bit (d.initial t g) i j=true ↔
      v.lab j=g ∨ (j<size v c ∧ v.lab j=0) ∧ ¬Remains v a b l r c h j ∧ T.deg j=g := by
  rw [Edit.initial,orBit,atLabel f.valid (by omega) lo hg,f.closureAt fin hj lo hg,f.closedAt hj,
    and_assoc]

theorem initialRem (hj : j<31) :
    bit (d.init t).rem i j=true ↔ j<size v c ∧ v.lab j=0 ∧ Remains v a b l r c h j := by
  change bit (cut (d.unknown t) (d.closed t)) i j=true ↔ _
  rw [cutBit,f.unknownAt hj,Bool.eq_false_iff,Ne,f.closedAt hj]
  grind

end Visit
end T31.Search.Packed
