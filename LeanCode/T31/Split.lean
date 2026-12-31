module
meta import T31Reader
public import T31.OneHot
public import T31.SlotAt

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h x y w k m : Nat}

theorem shutXor (b : bit (x ^^^ y) i j=false) : bit x i j=true ↔ bit y i j=true := by
  simp only [bit,Nat.testBit_xor] at *
  cases a : x.testBit (32*i+j) <;> cases c : y.testBit (32*i+j) <;> simp_all

theorem notFlip (hi : i<w) (hj : j<32) (off : bit (flip w x) i j=false) : bit x i j=true := by
  rw [Bool.eq_false_iff,Ne,flipBit hi hj] at off
  cases h : bit x i j <;> simp_all

theorem noCut (off : bit (cut x y) i j=false) (hit : bit x i j=true) : bit y i j=true := by
  rw [Bool.eq_false_iff,Ne,cutBit] at off
  cases h : bit y i j
  · exact False.elim (off ⟨hit,h⟩)
  · rfl

theorem largeOf (hi : i<w) (hj : j<32) (sx : Small w x) {P : Nat → Prop}
    (m : ∀ k, k<31 → (bit x i k=true ↔ P k))
    (ok : bit (flip w (three w x)) i j=false) : LargeArc P := by
  obtain ⟨u,hu,bu,v,hv,bv,k,hk,bk⟩ := (threeBit sx hi hj).mp (notFlip hi hj ok)
  have bound := lowOfSet sx hi hu bu
  exact ⟨u,bound,(m _ bound).mp bu,v,hv,(m _ (by omega)).mp bv,k,hk,(m _ (by omega)).mp bk⟩

namespace Visit
variable (f : Visit d i t v T a b l r c h)
include f

theorem putTAt (hk : k<31) (hj : j<31) :
    bit (d.putT k) i j=true ↔ putDart v a b c j k := by
  have j32 : j<32 := by omega
  have k32 : k<32 := by omega
  have rev : bit (revs d.w d.s k) i j = bit (rows d.s j) i k := transpose f.hi k32 j32 _
  simp only [Edit.putT,orBit,andBit,sp,sprayed f.hi j32,rev,atDart f.valid hj hk,
    f.pa _ j32,f.pa _ k32,f.pb _ j32,f.pb _ k32,f.picked _ j32,f.picked _ k32,putDart]
  grind

theorem putAt (hk : k<31) (hj : j<31) :
    bit (d.put k) i j=true ↔ putDart v a b c k j :=
  f.toFrame.newDart f.hc f.picked hk hj

theorem crossing (m : Nat) (hj : j<31)
    (none : bit (agg 31 fun k => sp d.w (cut m d.c) k &&& (d.put k ^^^ d.putT k) &&&
      cut (d.otherPart m) d.c) i j=false)
    (L : Arc m i k) (nk : k≠c) (R : otherArc v c h (Arc m i) j) (nj : j≠c) :
    putDart v a b c k j ↔ putDart v a b c j k := by
  have k31 := L.1
  have off : bit (d.put k ^^^ d.putT k) i j=false := by
    rw [Bool.eq_false_iff,Ne,aggBit (by decide)] at none
    apply Bool.eq_false_iff.mpr
    intro b
    apply none
    refine ⟨k,k31,?_⟩
    rw [andBit,andBit,sp,sprayed f.hi (by omega),cutBit,cutBit,f.otherAt hj]
    exact ⟨⟨⟨L.2,Bool.eq_false_iff.mpr (fun q => nk ((f.picked k (by omega)).mp q).symm)⟩,b⟩,
      R,Bool.eq_false_iff.mpr (fun q => nj ((f.picked j (by omega)).mp q).symm)⟩
  exact (f.putAt k31 hj).symm.trans ((shutXor off).trans (f.putTAt k31 hj))

variable (live : Live (d.live t) i) (ok : d.live t &&& d.checkSplit m = 0)
include live ok

theorem clearSplit (hj : j<32) : bit (d.checkSplit m) i j=false := by
  have off : bit (d.live t &&& d.checkSplit m) i j=false := by rw [ok];exact Nat.zero_testBit _
  apply Bool.eq_false_iff.mpr
  exact fun q => Bool.eq_false_iff.mp off ((andBit _ _ _ _).mpr ⟨live _ hj,q⟩)

theorem splitFacts (sp : SplitCase v l r c) (hj : j<31) :
    let R := otherArc v c h (Arc m i)
    (v.hole h j ↔ Arc m i j ∨ R j) ∧ (Arc m i j ∧ R j ↔ c=j) ∧
    (a=j → Arc m i j) ∧ (b=j → R j) ∧
    bit (flip d.w (three d.w m)) i j=false ∧
    bit (flip d.w (three d.w (d.otherPart m))) i j=false ∧
    ∀ k, Arc m i k → k≠c → R j → j≠c → (putDart v a b c k j ↔ putDart v a b c j k) := by
  have j32 : j<32 := by omega
  have off := f.clearSplit live ok j32
  rw [Edit.checkSplit,unsetOr,unsetOr] at off
  have both := off.1
  obtain ⟨invalid,cross⟩ := both
  have hs := (f.splitAt j32).mpr sp
  have red {x : Nat} (q : bit (d.split &&& x) i j=false) : bit x i j=false :=
    Bool.eq_false_iff.mpr (fun b => Bool.eq_false_iff.mp q ((andBit _ _ _ _).mpr ⟨hs,b⟩))
  have raw := red invalid
  simp only [unsetOr] at raw
  obtain ⟨⟨⟨⟨⟨x,y⟩,aa⟩,bb⟩,lt⟩,rt⟩ := raw
  have u := shutXor x
  have w := shutXor y
  have le : bit m i j=true ↔ Arc m i j := by simp [Arc,hj]
  rw [orBit,f.toFrame.here hj,le,f.otherAt hj] at u
  rw [andBit,le,f.otherAt hj,f.picked _ j32] at w
  exact ⟨u,w,fun e => le.mp (noCut aa ((f.pa _ j32).mpr e)),
    fun e => (f.otherAt hj m).mp (noCut bb ((f.pb _ j32).mpr e)),lt,rt,
    fun _ => f.crossing m hj (red cross)⟩
theorem suitable (tidy : Tidy d.s) (sh : Small d.w d.h) (sl : Small d.w m) :
    Suitable v a b l r c h (Arc m i) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro sc
  let L := Arc m i
  let R := otherArc v c h L
  have sm : Small d.w (d.otherPart m) :=
    lowOr (lowCut ((clearWh (d:=d) tidy).small d.w) m) f.smallC
  have rr {j : Nat} (b : R j) : j<31 := by
    rcases b with ⟨q,_⟩|rfl
    · exact ((f.valid.holes _ _).mp q).2.1
    · exact f.hc
  have facts := fun {j} (hj : j<31) => f.splitFacts live ok sc hj
  have z := facts (by decide : 0<31)
  have fl : L a := (facts f.left).2.2.1 rfl
  have fr : R b := (facts f.right).2.2.2.1 rfl
  refine ⟨?_,?_,fl,fr,?_,?_,?_,?_⟩
  · intro j
    by_cases q : j<31
    · exact (facts q).1
    · exact ⟨fun k => False.elim (q ((f.valid.holes _ _).mp k).2.1),
        fun g => False.elim (g.elim (fun p => q p.1) (fun p => q (rr p)))⟩
  · intro j
    by_cases q : j<31
    · exact (facts q).2.1
    · exact ⟨fun k => False.elim (q k.1.1),fun e => False.elim (q (e ▸ f.hc))⟩
  · exact largeOf f.hi (by decide : 0<32) sl
      (fun _ q => by simp [Arc,q]) z.2.2.2.2.1
  · exact largeOf f.hi (by decide : 0<32) sm (fun _ q => f.otherAt q m) z.2.2.2.2.2.1
  · intro u j lu uc rj jc
    exact (facts (rr rj)).2.2.2.2.2.2 u lu uc rj jc
  · intro q
    have e := (unsetOr.mp (f.clearSplit live ok (Nat.lt_trans f.right (by decide : 31<32)))).2
    exact Bool.eq_false_iff.mp e ((f.secondAt tidy sh (by decide : 3<4) f.right).mpr ⟨q,sc,fr⟩)

end Visit
end T31.Search.Packed
