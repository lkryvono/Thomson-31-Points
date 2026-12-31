module
meta import T31Reader
public import T31.Pairs

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
abbrev gain (v : View) (a b l r c j : Nat) :=
  a=j ∧ c≠l ∨ b=j ∧ c≠r ∨ c=j ∧ c≠v.n ∧ (c≠l ∨ c≠r)
abbrev twice (v : View) (l r c j : Nat) := c=j ∧ c≠l ∧ c≠r ∧ c≠v.n

def size (v : View) (c : Nat) := max v.n (c+1)
def pre (v : View) (j : Nat) := if j<v.n then v.drawn j else 2
def once (v : View) (a b l r c j : Nat) :=
  pre v j + (if gain v a b l r c j then 1 else 0)
def drawn (v : View) (a b l r c j : Nat) :=
  once v a b l r c j + (if twice v l r c j then 1 else 0)

def PlaneAt (i j : Nat) (m : Nat → Nat) (u : Nat) :=
  ∀ g, 3≤g → g≤7 → (bit (m g) i j=true ↔ g≤u)

variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h x y z u k : Nat}

theorem PlaneAt.bumpAt {m : Nat → Nat} {p : Prop} [Decidable p] (masks : PlaneAt i j m u)
    (used : bit x i j=true) (low : 2≤u) (inc : bit y i j=true ↔ p) :
    PlaneAt i j (bump x y m) (u+(if p then 1 else 0)) := by
  intro g lo hi
  rw [bump,orBit,andBit,masks _ lo hi,inc]
  by_cases q : g=3
  · rw [if_pos q,used]
    split <;> simp_all <;> omega
  · rw [if_neg q,masks _ (by omega) (by omega)]
    split <;> simp_all <;> omega

namespace Visit
variable (f : Visit d i t v T a b l r c h)
include f

theorem limitC : c≤v.n := f.co.whereC.elim (fun q => Nat.le_of_lt q.1) Nat.le_of_eq

theorem sizeLe : size v c≤31 := by
  have := f.real.size
  have := f.hc
  unfold size
  omega

theorem inSize : j<size v c ↔ j<v.n ∨ c=j := by
  have := f.limitC
  unfold size
  omega

theorem born (used : j<size v c) (new : ¬j<v.n) :
    j=c ∧ c=v.n ∧ drawn v a b l r c j=2 := by
  have := f.limitC
  have q := f.inSize.mp used
  have e : j=c := by omega
  have cnew : c=v.n := by omega
  have ca := f.co.corner.2.1
  have cb := f.co.corner.2.2
  have u : ¬gain v a b l r c j := by unfold gain;omega
  have w : ¬twice v l r c j := by unfold twice;omega
  rw [drawn,once,pre,if_neg u,if_neg w,if_neg new]
  exact ⟨e,cnew,rfl⟩

theorem usedAt (hj : j<31) : bit d.used i j=true ↔ j<size v c := by
  rw [Edit.used,orBit,atUsed f.valid f.hi hj,f.picked _ (by omega),f.inSize]

theorem freshD (hj : j<31) (no : ¬j<v.n) : total i j (degree d.w d.s) = 0 := by
  rw [degree,countEq i j _ (by simp),asFilter,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro k hk bit
  exact no ((f.valid.used j).mpr ⟨k,(atEdge f.valid f.hi (List.mem_range.mp hk) hj).mp bit⟩)

theorem initialD (used : j<size v c) : PlaneAt i j d.D (pre v j) := by
  intro g lo hi
  rw [pre,Edit.D]
  by_cases q : j<v.n
  · rw [if_pos q,thresholdExact f.real f.valid f.hi q lo (by omega)]
  · have eq := f.freshD (Nat.lt_of_lt_of_le used f.sizeLe) q
    rw [if_neg q,(digits i j (degree d.w d.s)).2 (by omega) _ lo hi]
    omega

theorem gainAt (hj : j<32) : bit d.oneMore i j=true ↔ gain v a b l r c j := by
  obtain ⟨aa,bb⟩ := f.toFrame.editFlags f.small f.hc f.picked hj
  rw [Edit.oneMore,orBit,orBit,andBit,andBit,andBit,cutBit,orBit,aa,bb,f.pa _ hj,f.pb _ hj,
    f.picked _ hj,(Bool.eq_false_iff.trans (not_congr (f.fresh hj)))]
  unfold gain; simp only [or_assoc,and_assoc]

theorem twiceAt (hj : j<32) : bit d.twoMore i j=true ↔ twice v l r c j := by
  obtain ⟨aa,bb⟩ := f.toFrame.editFlags f.small f.hc f.picked hj
  rw [Edit.twoMore,Edit.split,andBit,andBit,andBit,aa,bb,f.picked _ hj,
    flipBit f.hi hj,(Bool.eq_false_iff.trans (not_congr (f.fresh hj)))]
  exact and_congr_right (fun _ => and_assoc)

theorem twoLe : 2≤pre v j := by
  rw [pre]
  split
  · exact f.proper.minimum _ ‹_›
  · omega

theorem onceD (used : j<size v c) : PlaneAt i j d.D1 (once v a b l r c j) := by
  have j31 := Nat.lt_of_lt_of_le used f.sizeLe
  exact (f.initialD used).bumpAt ((f.usedAt j31).mpr used) f.twoLe (f.gainAt (by omega))

theorem finalD (used : j<size v c) : PlaneAt i j d.D2 (drawn v a b l r c j) := by
  have j31 := Nat.lt_of_lt_of_le used f.sizeLe
  have lo : 2≤once v a b l r c j := Nat.le_trans f.twoLe (Nat.le_add_right _ _)
  exact (f.onceD used).bumpAt ((f.usedAt j31).mpr used) lo (f.twiceAt (by omega))
end Visit
end T31.Search.Packed
