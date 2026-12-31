module
meta import T31Reader
public import T31.Growth

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
namespace Visit
variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h : Nat}
variable (f : Visit d i t v T a b l r c h)
include f

theorem upper (used : j<size v c) : drawn v a b l r c j ≤ T.deg j := by
  by_cases old : j<v.n
  · rw [drawn,once,pre,if_pos old]
    by_cases two : twice v l r c j
    · have one : gain v a b l r c j := .inr (.inr ⟨two.1,two.2.2.2,.inl two.2.1⟩)
      rw [if_pos one,if_pos two]
      obtain ⟨rfl,ne,nr,_⟩ := two
      exact f.real.missing2 old f.co.ne (T.sym f.co.ac) (T.sym f.co.bc)
        (View.flip (fun e => ne (f.co.acOld.mp e))) (View.flip (fun e => nr (f.co.bcOld.mp e)))
    rw [if_neg two,Nat.add_zero]
    split
    next inc =>
      rcases inc with ⟨rfl,no⟩|⟨rfl,no⟩|⟨rfl,_,no|no⟩
      · exact f.real.missing1 old f.co.ac (fun e => no (f.co.acOld.mp e))
      · exact f.real.missing1 old f.co.bc (fun e => no (f.co.bcOld.mp e))
      · exact f.real.missing1 old (T.sym f.co.ac) (View.flip (fun e => no (f.co.acOld.mp e)))
      · exact f.real.missing1 old (T.sym f.co.bc) (View.flip (fun e => no (f.co.bcOld.mp e)))
    next => exact (f.real.bounded old).1
  · rw [(f.born used old).2.2]
    have := (T.degrees _ (Nat.lt_of_lt_of_le used f.sizeLe)).1
    omega

theorem atEightLabel (hj : j<31) : T.deg j=8 ↔ v.lab j=8 := by
  have sm := f.prof.single
  constructor
  · intro j8
    have e : (basket T 8).length=t.d8 := f.proper.profile.total 8 (by decide) (by decide)
    have mem : j ∈ basket T 8 := by
      rw [basket,List.mem_filter,List.mem_range,beq_iff_eq]
      exact ⟨hj,j8⟩
    have pos := List.length_pos_of_mem mem
    have zero : v.lab 0=8 := (f.valid.labels _ _ (by decide : 8≠0)).mpr ⟨rfl,by omega⟩
    by_cases eq : j=0
    · exact eq.symm ▸ zero
    have old := f.occ 0 (by omega)
    have d0 := f.real.exactLab old (show v.lab 0≠0 by omega)
    have zmem : 0 ∈ basket T 8 := by
      rw [basket,List.mem_filter,List.mem_range,beq_iff_eq]
      exact ⟨by decide,by omega⟩
    have nd : [j,0].Nodup := by simp [eq]
    have sub : [j,0] ⊆ basket T 8 := by
      intro k hk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl <;> assumption
    have two : 2≤(basket T 8).length := nd.length_le_of_subset sub
    omega
  · intro h
    exact (f.real.exactLab (f.occ j (by omega)) (by omega)).symm.trans h

theorem noOverflow (hj : j<31) :
    bit (d.oneMore &&& d.D 7) i j=false ∧ bit (d.twoMore &&& d.D1 7) i j=false := by
  have j32 : j<32 := by omega
  have o (inc : gain v a b l r c j) : j<v.n := by
    have := f.limitC
    have := f.ha
    have := f.hb
    unfold gain at inc
    omega
  have lim (old : j<v.n) : v.drawn j=8 ∨ T.deg j≤7 := by
    have b := (T.degrees j hj).2
    by_cases j8 : T.deg j=8
    · have b8 := (atEight f.valid f.prof f.hi j32).mpr ((f.atEightLabel hj).mp j8)
      rw [←f.saturated,Edit.D,thresholdExact f.real f.valid f.hi old (by decide) (by decide)] at b8
      left
      have := (f.real.bounded old).1
      omega
    · right;omega
  rw [Bool.eq_false_iff,Bool.eq_false_iff,Ne,Ne,andBit,andBit,f.gainAt j32,f.twiceAt j32]
  constructor
  · rintro ⟨inc,high⟩
    have old := o inc
    have all := f.upper (f.inSize.mpr (.inl old))
    rw [Edit.D,thresholdExact f.real f.valid f.hi old (by decide) (by decide)] at high
    rw [drawn,once,pre,if_pos inc,if_pos old] at all
    have := lim old
    have := (T.degrees j hj).2
    omega
  · rintro ⟨two,high⟩
    have inc : gain v a b l r c j := .inr (.inr ⟨two.1,two.2.2.2,.inl two.2.1⟩)
    have old := o inc
    have used := f.inSize.mpr (.inl old)
    have all := f.upper used
    rw [f.onceD used _ (by decide) (by decide)] at high
    rw [drawn,if_pos two] at all
    have := lim old
    have := (T.degrees j hj).2
    rw [once,pre,if_pos inc,if_pos old] at all high
    omega

end Visit
end T31.Search.Packed
