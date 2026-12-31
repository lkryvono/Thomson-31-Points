module
meta import T31Reader
public import T31.Edit
public import T31.Safety

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed

def Remains (v : View) (a b l r c h j : Nat) :=
  (∃ h', h'≠h ∧ v.hole h' j) ∨
  ((v.hole h j ∧ ¬((a=j ∧ c=l) ∨ (b=j ∧ c=r)) ∨ c=j) ∧ l≠r)

variable {w i j x y a b : Nat}

theorem pointAt {k : Nat} (s : Small w x) (hi : i<w) (hk : k<31)
    (h : ∀ u, u<31 → (bit x i u = true ↔ u=k)) : Point x i k := by
  intro u hu
  by_cases q : u<31
  · exact (h u q).trans eq_comm
  · rw [show u=31 by omega,smallBit s hi]
    simp [Nat.ne_of_lt hk]

theorem samePoint (xa : Point x i a) (yb : Point y i b) (ha : a<31) :
    lane (x ^^^ y) i = 0 ↔ a=b := by
  rw [bitZero]
  constructor
  · intro h
    have e := h a (by omega)
    have one := (xa a (by omega)).mpr rfl
    have both : bit y i a = true := by
      unfold bit at *
      rw [Nat.testBit_xor,one] at e
      cases z : y.testBit (32*i+a) <;> simp_all
    exact ((yb a (by omega)).mp both).symm
  · rintro rfl u hu
    have eq := Bool.eq_iff_iff.mpr ((xa u hu).trans (yb u hu).symm)
    unfold bit at *
    rw [Nat.testBit_xor,eq,Bool.xor_self]

theorem share (xa : Point x i a) (yb : Point y i b) (ha : a<31) :
    lane (x &&& y) i = 0 ↔ a≠b := by
  rw [bitZero]
  constructor
  · intro h eq
    have z := (andBit x y i a).mpr ⟨(xa _ (by omega)).mpr rfl,(yb _ (by omega)).mpr eq.symm⟩
    exact Bool.false_ne_true ((h a (by omega)).symm.trans z)
  · intro neq u hu
    exact Bool.eq_false_iff.mpr (fun z => neq (((xa u hu).mp ((andBit ..).mp z).1).trans
      ((yb u hu).mp ((andBit ..).mp z).2).symm))

theorem absent {w x : Nat} (hi : i<w) (hj : j<32) (s : Small w x) :
    bit (flip w (nz w x)) i j = true ↔ lane x i = 0 := by
  rw [flipBit hi hj,testNZ hi hj s]
  simp

namespace Frame
variable {d : Edit} {t : Tables31} {v : View} {l r h c : Nat}
variable (f : Frame d i t v a b l r h)
include f

theorem ends : l<31 ∧ r<31 :=
  ⟨((f.valid.holes h l).mp (((f.edge.leftNeighbor l).mp rfl).1)).2.1,
   ((f.valid.holes h r).mp (((f.edge.rightNeighbor r).mp rfl).1)).2.1⟩

theorem points (safe : revs d.w d.s 31 = 0) :
    (Point d.lt i l ∧ Point d.rt i r) ∧ (Small d.w d.lt ∧ Small d.w d.rt) := by
  have sl : Small d.w d.lt :=
    lowAnd (lowCut (lowSel (by decide : 31≤32) (rowsLow safe) d.a) _) _
  have sr : Small d.w d.rt :=
    lowAnd (lowCut (lowSel (by decide : 32≤32) (revsLow d.w d.s) d.b) _) _
  exact ⟨⟨pointAt sl f.hi f.ends.1 (fun _ q => (f.tips q).1),
           pointAt sr f.hi f.ends.2 (fun _ q => (f.tips q).2)⟩,sl,sr⟩

theorem triangular (safe : revs d.w d.s 31 = 0) (hj : j<32) :
    bit d.tri i j = true ↔ l=r := by
  obtain ⟨⟨pl,pr⟩,sl,sr⟩ := f.points safe
  rw [Edit.tri,absent f.hi hj (lowXor sl sr),samePoint pl pr f.ends.1]

theorem editFlags (safe : revs d.w d.s 31 = 0) (hc : c<31) (cc : Point d.c i c) (hj : j<32) :
    (bit d.ad i j = true ↔ c≠l) ∧ (bit d.bd i j = true ↔ c≠r) := by
  obtain ⟨⟨pl,pr⟩,sl,sr⟩ := f.points safe
  rw [Edit.ad,Edit.bd,absent f.hi hj (lowAndR _ sl),absent f.hi hj (lowAndR _ sr),
      share cc pl hc,share cc pr hc]
  trivial

theorem openExact (safe : revs d.w d.s 31 = 0) (hc : c<31) (cc : Point d.c i c)
    (hj : j<31) :
    bit d.opened i j = true ↔ Remains v a b l r c h j := by
  have hj' : j<32 := by omega
  have aa : Point d.a i a := onePoint f.edge.left
  have bb : Point d.b i b := onePoint f.edge.right
  obtain ⟨la,rb⟩ := f.editFlags safe hc cc hj'
  rw [Edit.opened,orBit,f.elsewhere hj,andBit,Edit.single,orBit,cutBit,f.here hj,cc _ hj']
  simp only [flipBit f.hi hj',Bool.eq_false_iff,Ne,orBit,andBit,aa _ hj',bb _ hj',
    la,rb,f.triangular safe hj',Classical.not_not,Remains]

theorem newDart (hc : c<31) (cc : Point d.c i c) {u : Nat} (hu : u<31) (hj : j<31) :
    bit (d.put u) i j = true ↔ v.dart u j ∨ a=u ∧ b=j ∨ b=u ∧ c=j ∨ c=u ∧ a=j := by
  have aa : Point d.a i a := onePoint f.edge.left
  have bb : Point d.b i b := onePoint f.edge.right
  have U : u<32 := by omega
  have J : j<32 := by omega
  simp only [Edit.put,orBit,andBit,sp,sprayed f.hi J,atDart f.valid hu hj,aa u U,bb u U,
     cc u U,aa j J,bb j J,cc j J,or_assoc]

end Frame
end T31.Search.Packed
