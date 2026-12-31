module
meta import T31Reader
public import T31.Aggregate

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed
open Words

def holes (s : State31) (j : Nat) := col s (holeCol j)
structure Edit where
  s : State31
  w : Nat
  a : Nat
  b : Nat
  c : Nat
  h : Nat

namespace Edit
def wh (d : Edit) := sel d.w 4 d.h (holes d.s)
def other (d : Edit) := agg 4 fun k => cut (holes d.s k) (sp d.w d.h k)
def out (d : Edit) (v : Nat) := sel d.w 31 v (rows d.s)
def back (d : Edit) (v : Nat) := sel d.w 32 v (revs d.w d.s)
def nbr (d : Edit) (v : Nat) := d.out v ||| d.back v
def lt (d : Edit) := cut (d.out d.a) (d.back d.a) &&& d.wh
def rt (d : Edit) := cut (d.back d.b) (d.out d.b) &&& d.wh
def tri (d : Edit) := flip d.w (nz d.w (d.lt ^^^ d.rt))
def ad (d : Edit) := flip d.w (nz d.w (d.c &&& d.lt))
def bd (d : Edit) := flip d.w (nz d.w (d.c &&& d.rt))
def single (d : Edit) := cut d.wh ((d.a &&& flip d.w d.ad) ||| (d.b &&& flip d.w d.bd)) ||| d.c
def opened (d : Edit) := d.other ||| (d.single &&& flip d.w d.tri)
def put (d : Edit) (j : Nat) :=
  rows d.s j ||| (sp d.w d.a j &&& d.b) ||| (sp d.w d.b j &&& d.c) ||| (sp d.w d.c j &&& d.a)
def putT (d : Edit) (j : Nat) :=
  revs d.w d.s j ||| (sp d.w d.a j &&& d.c) ||| (sp d.w d.b j &&& d.a) ||| (sp d.w d.c j &&& d.b)
end Edit

def Point (x i v : Nat) : Prop := ∀ j, j<32 → (bit x i j = true ↔ v=j)

theorem onePoint {i x a : Nat} (h : One (bitsAt x i) a) : Point x i a := by
  intro j hj
  rw [← h j]
  exact ⟨fun s => ⟨hj,s⟩,fun ⟨_,s⟩ => s⟩

theorem pointRange {i x a : Nat} (h : One (bitsAt x i) a) : a<32 := by
  obtain ⟨l,_⟩ := (h a).mpr rfl
  exact l

def graph (d : Edit) (i : Nat) : Edge := EdgeAt d.a d.b d.h i

theorem atHole {t : Tables31} {s : State31} {v : View} {i j k : Nat}
    (e : Encoded t (payload s i) v) (hj : j<4) (hk : k<31) :
    bit (holes s j) i k = true ↔ v.hole j k := by
  have known : ∀ a : Fin 4, ∀ b : Fin 31, ∀ y : State31, ∀ i,
      payload y i (holeCol a.val) ⟨b.val,by omega⟩ =
      bit (holes y a.val) i b.val := by
    intro a b y i
    obtain ⟨a,m⟩ := a
    have q : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    rcases q with rfl|rfl|rfl|rfl <;> rfl
  have bitEq := known ⟨j,hj⟩ ⟨k,hk⟩ s i
  rw [e.holes]
  exact ⟨fun h => ⟨hj,hk,⟨by omega,bitEq.trans h⟩⟩,fun ⟨_,_,_,h⟩ => bitEq.symm.trans h⟩

structure Frame (d : Edit) (i : Nat) (t : Tables31) (v : View) (a b l r h : Nat) : Prop where
  hi : i<d.w
  valid : Encoded t (payload d.s i) v
  edge : AtEdge v (graph d i) a b l r h
  left : a<31
  right : b<31
  hole : h<4

namespace Frame
variable {d : Edit} {i : Nat} {t : Tables31} {v : View} {a b l r h : Nat}
variable (f : Frame d i t v a b l r h)
include f

theorem here {j : Nat} (hj : j<31) :
    bit d.wh i j = true ↔ v.hole h j := by
  have one := onePoint (x:=d.h) (i:=i) f.edge.whichHole
  rw [Edit.wh,selOne f.hi (by decide) (by omega) f.hole
    (fun u hu => (one u (by omega)).trans eq_comm),atHole f.valid f.hole hj]

theorem elsewhere {j : Nat} (hj : j<31) :
    bit d.other i j = true ↔ ∃ k, k≠h ∧ v.hole k j := by
  have one := onePoint (x:=d.h) (i:=i) f.edge.whichHole
  rw [Edit.other,aggBit (by decide)]
  constructor
  · rintro ⟨k,hk,b⟩
    rw [cutBit,sp,sprayed f.hi (by omega),atHole f.valid hk hj,Bool.eq_false_iff,Ne,
      one k (by omega)] at b
    exact ⟨k,Ne.symm b.2,b.1⟩
  · rintro ⟨k,neq,hole⟩
    have hk := ((f.valid.holes _ _).mp hole).1
    refine ⟨k,hk,?_⟩
    rw [cutBit,sp,sprayed f.hi (by omega),atHole f.valid hk hj,Bool.eq_false_iff,Ne,
      one k (by omega)]
    exact ⟨hole,Ne.symm neq⟩

theorem links {j x u : Nat} (hj : j<31) (hu : u<31) (key : Point x i u) :
    (bit (d.out x) i j = true ↔ v.dart u j) ∧ (bit (d.back x) i j = true ↔ v.dart j u) := by
  have eq (z : Nat → Nat) := selOne f.hi (by decide : 31≤32) (show j<32 by omega)
    hu (x:=x) (fun k hk => (key _ (by omega)).trans eq_comm) z
  have et (z : Nat → Nat) := selOne f.hi (by decide : 32≤32) (show j<32 by omega)
    (show u<32 by omega) (x:=x) (fun k hk => (key _ hk).trans eq_comm) z
  rw [Edit.out,Edit.back,eq,et,revs,transpose f.hi (by omega) (by omega),
    atDart f.valid hj hu,atDart f.valid hu hj]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem tips {j : Nat} (hj : j<31) :
    (bit d.lt i j = true ↔ j=l) ∧ (bit d.rt i j = true ↔ j=r) := by
  obtain ⟨a1,a2⟩ := f.links hj f.left (onePoint f.edge.left)
  obtain ⟨b1,b2⟩ := f.links hj f.right (onePoint f.edge.right)
  rw [Edit.lt,Edit.rt,andBit,andBit,cutBit,cutBit,Bool.eq_false_iff,Bool.eq_false_iff,Ne,Ne,
    a1,a2,b1,b2,f.here hj]
  exact ⟨and_comm.trans (f.edge.leftNeighbor j).symm,and_comm.trans (f.edge.rightNeighbor j).symm⟩

end Frame
end T31.Search.Packed
