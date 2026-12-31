module
meta import T31Reader
public import T31.ForcedAll
public import T31.Options

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

-- Only scalar strengthenings of the original R4 view.
structure Proper (T : Target) (t : Tables31) (v : View) : Prop where
  real : Real T v
  occ : Occupied v
  profile : Quotas T t
  irreflexive : ∀ j, j<31 → ¬T.adj j j
  minimum : ∀ j, j<v.n → 2≤v.drawn j

structure Visit (d : Edit) (i : Nat) (t : Tables31) (v : View) (T : Target) (a b l r c h : Nat) : Prop
    extends Valid d i t v T, Frame d i t v a b l r h where
  co : Corners T v a b l r c h
  proper : Proper T t v
  smallA : Small d.w d.a
  smallB : Small d.w d.b
  smallC : Small d.w d.c
  picked : Point d.c i c

variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h x y z u : Nat}

theorem lowOfSet {w : Nat} (s : Small w x) (hi : i<w) (hj : j<32) (b : bit x i j=true) : j<31 := by
  by_cases e : j=31
  · rw [e,smallBit s hi] at b
    contradiction
  omega

def Neighbors (T : Target) (i x a : Nat) : Prop :=
  ∀ j, j<32 → bit x i j=true → j<31 ∧ T.adj a j

theorem Neighbors.grow (s : Neighbors T i x a) (q : Point y i b) (hb : b<31) (e : T.adj a b) :
    Neighbors T i (x ||| y) a := by
  intro j hj set
  rw [orBit,q _ hj] at set
  rcases set with m|rfl
  · exact s _ hj m
  · exact ⟨hb,e⟩

namespace Visit
variable (f : Visit d i t v T a b l r c h)
include f

theorem pa : Point d.a i a := onePoint f.edge.left
theorem pb : Point d.b i b := onePoint f.edge.right
theorem hc : c<31 := f.co.corner.1
theorem ha : a<v.n := (f.real.dom f.co.base).2
theorem hb : b<v.n := (f.real.dom f.co.base).1

theorem nbrs (hu : u<31) (key : Point x i u) : Neighbors T i (d.nbr x) u := by
  intro j hj set
  have sm := lowOfSet (smallNbr (d:=d) f.small x) f.hi hj set
  exact ⟨sm,f.real.adj ((f.toFrame.nbrAt sm hu key).mp set)⟩

theorem nA : Neighbors T i d.A a := (f.nbrs f.left f.pa).grow f.picked f.hc f.co.ac
theorem nB : Neighbors T i d.B b := (f.nbrs f.right f.pb).grow f.picked f.hc f.co.bc
theorem nC : Neighbors T i d.C c := by
  intro j hj set
  rw [Edit.C,orBit,orBit,f.pa _ hj,f.pb _ hj] at set
  rcases set with m|rfl|rfl
  · exact f.nbrs f.hc f.picked _ hj m
  · exact ⟨f.left,T.sym f.co.ac⟩
  · exact ⟨f.right,T.sym f.co.bc⟩

theorem lowA : Small d.w d.A := lowOr (smallNbr (d:=d) f.small _) f.smallC
theorem lowB : Small d.w d.B := lowOr (smallNbr (d:=d) f.small _) f.smallC

theorem fresh (hj : j<32) : bit d.fresh i j=true ↔ c=v.n := by
  rw [Edit.fresh,nonzeroIff f.hi hj (lowAndR _ f.smallC)]
  have hc := f.hc
  constructor
  · rintro ⟨k,hk,h⟩
    rw [andBit,f.picked _ hk] at h
    obtain ⟨q,rfl⟩ := h
    exact (f.toValid.nextAt hc).mp q
  · intro q
    refine ⟨c,by omega,?_⟩
    rw [andBit,f.picked _ (by omega),f.toValid.nextAt hc]
    exact ⟨q,rfl⟩

end Visit
end T31.Search.Packed
