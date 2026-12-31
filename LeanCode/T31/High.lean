module
meta import T31Reader
public import T31.Hygiene
public import T31.Guarded

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

theorem clearAgg {f : Nat → Nat} {n : Nat} (hn : n≤32) (s : ∀ j, j<n → Clear (f j)) :
    Clear (agg n f) := by
  intro i
  rw [Bool.eq_false_iff,Ne,aggBit hn]
  rintro ⟨j,hj,b⟩
  exact Bool.eq_false_iff.mp (s j hj i) b

variable {d : Edit} {l j : Nat}

theorem clearWh (h : Tidy d.s) : Clear d.wh :=
  Clear.ofBound (lowSel (by decide : 4≤32) (f:=holes d.s) (fun k hk => (h k hk).small d.w) d.h)
    (fitSel (by decide : 4≤32) d.w d.h (holes d.s))
theorem clearOther (h : Tidy d.s) : Clear d.other :=
  clearAgg (f:=fun k => cut (holes d.s k) (sp d.w d.h k)) (by decide : 4≤32) (fun k hk => (h k hk).remove (sp d.w d.h k))
theorem clearSingle (h : Tidy d.s) (c : Clear d.c) : Clear d.single :=
  ((clearWh (d:=d) h).remove _).join c
theorem clearOpen (h : Tidy d.s) (c : Clear d.c) : Clear d.opened :=
  (clearOther (d:=d) h).join ((clearSingle h c).left _)
theorem clearRight (h : Tidy d.s) (c : Clear d.c) (l : Nat) : Clear (d.otherPart l) :=
  ((clearWh (d:=d) h).remove l).join c
theorem clearShift (h : Tidy d.s) (hj : j<4) : Clear (d.shift j) := by
  rw [shiftEq]
  apply (h j hj).switch
  split
  · exact h _ (by omega)
  · exact Clear.zero

theorem clearInsert (h : Tidy d.s) (c : Clear d.c) (left : Clear l) (hj : j<4) :
    Clear (d.insert l j) := by
  have one : Clear (d.leading l) := (left.switch (clearSingle h c) _).left _
  rw [Edit.insert]
  apply ((clearShift (d:=d) h hj).join (one.left _)).join
  split
  · exact Clear.zero
  · exact Clear.right _ (clearRight h c l)

variable {t : Tables31} {s : Run31} {u : Data31} {b : Size31}

theorem todoLow (ok : (output t s).bad=0) :
    Small (hintsOf s.tape).width (hintsOf s.tape).todo := by
  let z := hintsOf s.tape
  have C : Controls t (beforeBranch s) z ⟨(startsOf s).active,0⟩ :=
    controls_ok _ _ _ _ rfl ok
  apply smallFrom
  intro k hk
  have low := Words.low_bit (w:=z.width) hk (by decide : 31<32)
  have e := congrArg (fun x : Nat => x.testBit (32*k+31)) (xorOK C.safe)
  simp only [Nat.testBit_or,low] at e
  exact e.symm

theorem clearC (ok : (output t s).bad=0) : Clear (edit t s).c := by
  let z := hintsOf s.tape
  have fit : FitsWord z.width z.todo := wordMask _
  exact (Clear.ofBound (todoLow ok) fit).left _

theorem clearLeft (ok : (output t s).bad=0) : Clear (hintsOf s.tape).left := by
  have sm := (compiled t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ rfl ok).2.2.1
  have fit : FitsWord (hintsOf s.tape).width (hintsOf s.tape).left := wordMask _
  exact Clear.ofBound sm fit

theorem tidyStep (ok : (output t s).bad=0) (h : Tidy s.frontier) : Tidy (step31 t s).frontier := by
  have out : Tidy (output t s) := by
    intro k hk
    rewrite [(checked t s).1 k hk]
    exact clearInsert (d:=edit t s) (Tidy.before (r:=s) h) (clearC ok) (clearLeft ok) hk
  exact out.trim.down _ _ _

theorem tidyAt (ok : check31 t b u=0) (root : Tidy (root31 u.root))
    {n : Nat} (hn : n≤b.levels) : Tidy (levels31 t u n).frontier := by
  induction n with
  | zero => exact root
  | succ n ih => exact tidyStep (s:=levels31 t u n) (t:=t) (cleanBefore ok hn).1 (ih (by omega))

end
end T31.Search.Packed
