module
meta import T31Reader
public import T31.Visit
public import T31.Insert

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
abbrev SplitCase (v : View) (l r c : Nat) := c≠l ∧ c≠r ∧ c≠v.n

def Arc (m i : Nat) (j : Nat) := j<31 ∧ bit m i j=true
def otherArc (v : View) (c h : Nat) (L : Nat → Prop) (j : Nat) :=
  v.hole h j ∧ ¬L j ∨ c=j
def sameArc (v : View) (a b l r c h j : Nat) :=
  v.hole h j ∧ ¬((a=j ∧ c=l) ∨ (b=j ∧ c=r)) ∨ c=j
def firstArc (v : View) (a b l r c h : Nat) (L : Nat → Prop) (j : Nat) :=
  (if SplitCase v l r c then L j else sameArc v a b l r c h j) ∧ l≠r
def stayHole (v : View) (h k j : Nat) :=
  if k<h then v.hole k j else k<3 ∧ v.hole (k+1) j
def existsHole (v : View) (h k : Nat) := ∃ j, j<31 ∧ stayHole v h k j
def vacantSlot (v : View) (h k : Nat) :=
  (k=0 ∨ existsHole v h (k-1)) ∧ ¬existsHole v h k

def inserted (v : View) (a b l r c h : Nat) (L : Nat → Prop) (k j : Nat) :=
  k<4 ∧ j<31 ∧ (stayHole v h k j ∨
    firstArc v a b l r c h L j ∧ vacantSlot v h k ∨
    k≠0 ∧ vacantSlot v h (k-1) ∧ SplitCase v l r c ∧ otherArc v c h L j)

def putDart (v : View) (a b c u j : Nat) :=
  v.dart u j ∨ a=u ∧ b=j ∨ b=u ∧ c=j ∨ c=u ∧ a=j

def LargeArc (L : Nat → Prop) :=
  ∃ x, x<31 ∧ L x ∧ ∃ y, y<x ∧ L y ∧ ∃ z, z<y ∧ L z

structure Suitable (v : View) (a b l r c h : Nat) (L : Nat → Prop) : Prop where
  range : ∀ j, L j → j<31
  split : SplitCase v l r c →
    let R := otherArc v c h L
    (∀ j, v.hole h j ↔ L j ∨ R j) ∧
    (∀ j, L j ∧ R j ↔ c=j) ∧ L a ∧ R b ∧ LargeArc L ∧ LargeArc R ∧
    (∀ u j, L u → u≠c → R j → j≠c → (putDart v a b c u j ↔ putDart v a b c j u)) ∧
    ¬ vacantSlot v h 3

variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h x k : Nat}

theorem pointLane (p : Point x i h) (hh : h<31) : lane x i=2^h := by
  have sm : 2^h < 2^32 := Nat.pow_lt_pow_right (by decide) (by omega)
  apply laneExt (laneLt _ _) sm
  intro j hj
  rw [laneBit _ _ hj,Nat.testBit_two_pow]
  exact Bool.eq_iff_iff.mpr ((p j hj).trans (by simp [eq_comm]))

theorem belowBit (hi : i<d.w) (sm : Small d.w d.h) (p : Point d.h i h)
    (hh : h<4) (hk : k<4) : bit d.preH i k=true ↔ k<h := by
  have e : d.preH = Words.low d.w + d.h := by
    unfold Edit.preH Words.low Words.guard
    rw [Nat.shiftLeft_eq]
    omega
  rw [←laneBit _ _ (by omega),e,plusMask sm hi,pointLane p (by omega)]
  have check : ∀ a b : Fin 4, (2147483647 + 2^a.val : Nat).testBit b.val=true ↔ b.val<a.val := by decide
  exact check ⟨h,hh⟩ ⟨k,hk⟩

namespace Visit
variable (f : Visit d i t v T a b l r c h)
include f

theorem splitAt (hj : j<32) : bit d.split i j=true ↔ SplitCase v l r c := by
  obtain ⟨aa,bb⟩ := f.toFrame.editFlags f.small f.hc f.picked hj
  rw [Edit.split,andBit,andBit,aa,bb,flipBit f.hi hj,
    (Bool.eq_false_iff.trans (not_congr (f.fresh hj)))]
  exact and_assoc

theorem ph : Point d.h i h := onePoint f.edge.whichHole

theorem shiftAt (sm : Small d.w d.h) (hk : k<4) (hj : j<31) :
    bit (d.shift k) i j=true ↔ stayHole v h k j := by
  rw [shiftEq,muxBit,sp,sprayed f.hi (by omega)]
  simp only [belowBit f.hi sm f.ph f.hole hk,stayHole]
  split
  · exact atHole f.valid hk hj
  · by_cases s : k<3
    · rw [if_pos s,atHole f.valid (by omega) hj]
      simp [s]
    · rw [if_neg s]
      simp [bit,s]

theorem singleAt (hj : j<31) : bit d.single i j=true ↔ sameArc v a b l r c h j := by
  have j32 : j<32 := by omega
  obtain ⟨aa,bb⟩ := f.toFrame.editFlags f.small f.hc f.picked j32
  have ad : bit d.ad i j=false ↔ c=l := by rw [Bool.eq_false_iff,Ne,aa];simp
  have bd : bit d.bd i j=false ↔ c=r := by rw [Bool.eq_false_iff,Ne,bb];simp
  simp only [Edit.single,orBit,cutBit,Bool.eq_false_iff,Ne,andBit,
    f.toFrame.here hj,f.pa _ j32,f.pb _ j32,flipBit f.hi j32,f.picked _ j32,aa,bb,
    Classical.not_not,sameArc]

theorem leadingAt (hj : j<31) (m : Nat) :
    bit (d.leading m) i j=true ↔ firstArc v a b l r c h (Arc m i) j := by
  have j32 : j<32 := by omega
  rw [Edit.leading,andBit,muxBit,flipBit f.hi j32,
    (Bool.eq_false_iff.trans (not_congr (f.toFrame.triangular f.small j32))),firstArc]
  simp only [f.splitAt j32]
  split
  · simp [Arc,hj]
  · rw [f.singleAt hj]

theorem otherAt (hj : j<31) (m : Nat) :
    bit (d.otherPart m) i j=true ↔ otherArc v c h (Arc m i) j := by
  rw [Edit.otherPart,orBit,cutBit,f.toFrame.here hj,f.picked _ (by omega),Bool.eq_false_iff]
  simp only [otherArc,Arc,hj,true_and,Ne]
end Visit
end T31.Search.Packed
