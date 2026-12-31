module
public import T31.Pilot.Pay
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Pilot
open Wild Relay
noncomputable section

def selectHeader (n x i : Nat) :=
  collect (fun j => if 35≤j ∧ j<39 then
      x >>> (1280+(32*n*(j-35)+32*i)) else x >>> (32*j)) 40

theorem selectRow (n x i : Nat) : fanRow n x i = rawRow (selectHeader n x i) := by
  funext c j
  by_cases z : c=Col.lane
  · subst c;rfl
  have bound : idx c<40 := by cases c <;> first | decide | contradiction
  have raw : rawRow (selectHeader n x i) c j =
      (selectHeader n x i).testBit (32*idx c+j.val) := by cases c <;> first | rfl | contradiction
  rw [raw,selectHeader,collectRead _ _ _ _ bound j.isLt]
  cases c <;> first | contradiction | simp [idx,fanRow,rawRow,Nat.testBit_shiftRight,Nat.add_assoc]

def Many (n : Nat) (t : Tables31) (o : Offer) :=
  ∀ {Ω : Family}, Atlas t Ω → Due t Ω o → ∀ i, i<n → ¬Models t Ω (fanRow n o.root i)

theorem forestPaid (n : Nat) (t : Tables31) (b : Size31) (d : Data31) (a : Advice) (z : Nat)
    (ready : ReadyHeader d.root)
    (u : Joint.before t b d a (fanEnd n t b d) z=0)
    (v : SparseFee.row t a (fanEnd n t b d) z=0) :
    Many n t (offer b d a 0 []) := by
  intro Ω atlas due i hi
  exact Wild.forestExclusion (m:=Memo.method a) (a:=a) (b:=b) (d:=d)
    atlas (fun T v p g => ⟨(due T v p g).1,(due T v p g).2.1⟩)
    (fun T v p g => (due T v p g).2.2) ready
    (SparseFee.collected t b d a (fanEnd n t b d) z u v) hi

theorem one {n : Nat} {t : Tables31} {o : Offer} {i x : Nat} (h : Many n t o) (hi : i<n)
    (e : selectHeader n o.root i=x) : Proved t {o with root := x} := by
  intro Ω atlas due _
  have g := h atlas due i hi
  rw [selectRow,e] at g
  exact g
end
end T31.Search.Packed.Pilot
