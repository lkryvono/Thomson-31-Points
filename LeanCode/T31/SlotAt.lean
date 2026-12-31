module
meta import T31Reader
public import T31.Slot
public import T31.High

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
namespace Visit
variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h x k m : Nat}
variable (f : Visit d i t v T a b l r c h) (tidy : Tidy d.s) (sh : Small d.w d.h)
include f tidy sh

theorem hereAt (hk : k<4) (hj : j<32) :
    bit (d.here k) i j=true ↔ existsHole v h k := by
  have sm := (clearShift (d:=d) tidy hk).small d.w
  rw [Edit.here,nonzeroIff f.hi hj sm]
  constructor
  · rintro ⟨p,hp,b⟩
    have le := lowOfSet sm f.hi hp b
    exact ⟨p,le,(f.shiftAt sh hk le).mp b⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨p,by omega,(f.shiftAt sh hk hp).mpr e⟩

theorem stopAt (hk : k<4) (hj : j<32) : bit (d.stop k) i j=true ↔ vacantSlot v h k := by
  rw [Edit.stop,cutBit,Bool.eq_false_iff,Ne,f.hereAt tidy sh hk hj,vacantSlot]
  by_cases q : k=0
  · have full : bit (Words.rep d.w) i j=true := inWidth f.hi j hj
    rw [if_pos q,full]
    simp [q]
  · rw [if_neg q,f.hereAt tidy sh (by omega) hj]
    simp [q]

theorem secondAt (hk : k<4) (hj : j<31) :
    bit (d.second m k) i j=true ↔
      vacantSlot v h k ∧ SplitCase v l r c ∧ otherArc v c h (Arc m i) j := by
  rw [Edit.second,andBit,andBit,f.stopAt tidy sh hk (by omega),f.splitAt (by omega),
    f.otherAt hj,and_assoc]

theorem insertAt (hk : k<4) (hj : j<31) :
    bit (d.insert m k) i j=true ↔ inserted v a b l r c h (Arc m i) k j := by
  rw [Edit.insert,orBit,orBit,andBit,f.shiftAt sh hk hj,f.leadingAt hj,f.stopAt tidy sh hk (by omega),
    inserted,and_iff_right hk,and_iff_right hj]
  by_cases q : k=0
  · rw [if_pos q,show bit 0 i j=false from Nat.zero_testBit _]
    simp [q]
  · rw [if_neg q,f.secondAt tidy sh (by omega) hj]
    simp [q,or_assoc]
end Visit
end T31.Search.Packed
