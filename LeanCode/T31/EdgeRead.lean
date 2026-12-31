module
meta import T31Reader
public import T31.OneHot

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

structure Boundary (v : View) (a b l r h : Nat) : Prop where
  base : v.dart b a
  reverse : ¬v.dart a b
  first : v.hole h a
  last : v.hole h b
  left : ∀ j, j=l ↔ v.hole h j ∧ v.dart a j ∧ ¬v.dart j a
  right : ∀ j, j=r ↔ v.hole h j ∧ v.dart j b ∧ ¬v.dart b j

variable {d : Edit} {t : Tables31} {v : View} {x i j k a b l r h : Nat}

theorem pointLinks (e : Encoded t (payload d.s i) v) (hi : i<d.w)
    (hj : j<31) (hu : a<31) (key : Point x i a) :
    (bit (d.out x) i j = true ↔ v.dart a j) ∧ (bit (d.back x) i j = true ↔ v.dart j a) := by
  have eq (z : Nat → Nat) := selOne hi (by decide : 31≤32) (show j<32 by omega)
    hu (x:=x) (fun k hk => (key _ (by omega)).trans eq_comm) z
  have et (z : Nat → Nat) := selOne hi (by decide : 32≤32) (show j<32 by omega)
    (show a<32 by omega) (x:=x) (fun k hk => (key _ hk).trans eq_comm) z
  rw [Edit.out,Edit.back,eq,et,revs,transpose hi (by omega) (by omega),
    atDart e hj hu,atDart e hu hj]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem pointHole (e : Encoded t (payload d.s i) v) (hi : i<d.w)
    (hh : h<4) (ph : Point d.h i h) (hj : j<31) :
    bit d.wh i j=true ↔ v.hole h j := by
  rw [Edit.wh,selOne hi (by decide) (by omega) hh (fun _ _ => (ph _ (by omega)).trans eq_comm),
      atHole e hh hj]

theorem onEdge (e : Encoded t (payload d.s i) v) (hi : i<d.w) (ok : EdgeBits d i)
    (ha : a<31) (hb : b<31) (hh : h<4) (hl : l<31) (hr : r<31)
    (pa : Point d.a i a) (pb : Point d.b i b) (ph : Point d.h i h)
    (pl : Point d.lt i l) (pr : Point d.rt i r) :
    Boundary v a b l r h := by
  have wh (j : Nat) (hj : j<31) : a=j ∨ b=j → v.hole h j := by
    have q := ok.endpoints j (by omega)
    rw [Bool.eq_false_iff,Ne,cutBit,orBit,pa _ (by omega),pb _ (by omega),
      Bool.eq_false_iff,Ne,pointHole e hi hh ph hj] at q
    intro x
    exact Classical.byContradiction (fun n => q ⟨x,n⟩)
  have link := ok.base b (by omega)
  obtain ⟨out,back⟩ := pointLinks (d:=d) e hi hb ha pa
  rw [Bool.eq_false_iff,Ne,cutBit,pb _ (by omega),Bool.eq_false_iff,Ne,cutBit,back,
    Bool.eq_false_iff,Ne,out] at link
  have eab : v.dart b a ∧ ¬v.dart a b := Classical.byContradiction (fun n => link ⟨rfl,n⟩)
  refine ⟨eab.1,eab.2,wh _ ha (.inl rfl),wh _ hb (.inr rfl),?_,?_⟩
  · intro j
    by_cases q : j<31
    · obtain ⟨a1,a2⟩ := pointLinks (d:=d) e hi q ha pa
      rw [eq_comm,←pl _ (by omega),Edit.lt,andBit,cutBit,Bool.eq_false_iff,Ne,
        a1,a2,pointHole e hi hh ph q]
      exact and_comm
    · exact ⟨fun eq => False.elim (q (eq.symm ▸ hl)),
        fun g => False.elim (q ((e.holes _ _).mp g.1).2.1)⟩
  · intro j
    by_cases q : j<31
    · obtain ⟨b1,b2⟩ := pointLinks (d:=d) e hi q hb pb
      rw [eq_comm,←pr _ (by omega),Edit.rt,andBit,cutBit,Bool.eq_false_iff,Ne,
        b1,b2,pointHole e hi hh ph q]
      exact and_comm
    · exact ⟨fun eq => False.elim (q (eq.symm ▸ hr)),
        fun g => False.elim (q ((e.holes _ _).mp g.1).2.1)⟩

theorem readEdge (e : Encoded t (payload d.s i) v) (hi : i<d.w)
    (ok : d.checkEdge = 0) (sa : Small d.w d.a) (sb : Small d.w d.b)
    (hole : d.h = Words.hole d.w x) (small : revs d.w d.s 31=0) :
    ∃ a b l r h, AtEdge v (graph d i) a b l r h ∧ Boundary v a b l r h := by
  have z := atCheck hi ok
  have sh : Small d.w d.h ∧ ∀ k, k<32 → bit d.h i k=true → k<4 := by
    rw [hole]
    exact holesPoint hi x
  have sl : Small d.w d.lt :=
    lowAnd (lowCut (lowSel (by decide : 31≤32) (rowsLow small) d.a) _) _
  have sr : Small d.w d.rt :=
    lowAnd (lowCut (lowSel (by decide : 32≤32) (revsLow d.w d.s) d.b) _) _
  have one (u : Nat) (su : Small d.w u)
      (hx : u=d.a ∨ u=d.b ∨ u=d.h ∨ u=d.lt ∨ u=d.rt) :=
    singlePoint hi su (z.single u hx).1 (z.single u hx).2
  obtain ⟨a,ha,pa⟩ := one _ sa (.inl rfl)
  obtain ⟨b,hb,pb⟩ := one _ sb (.inr (.inl rfl))
  obtain ⟨h,hh,ph⟩ := one _ sh.1 (.inr (.inr (.inl rfl)))
  obtain ⟨l,hl,pl⟩ := one _ sl (.inr (.inr (.inr (.inl rfl))))
  obtain ⟨r,hr,pr⟩ := one _ sr (.inr (.inr (.inr (.inr rfl))))
  have h4 := sh.2 h (by omega) ((ph _ (by omega)).mpr rfl)
  have bd := onEdge e hi z ha hb h4 hl hr pa pb ph pl pr
  exact ⟨a,b,l,r,h,⟨pointOne pa ha,pointOne pb hb,pointOne ph hh,bd.left,bd.right⟩,bd⟩

end T31.Search.Packed
