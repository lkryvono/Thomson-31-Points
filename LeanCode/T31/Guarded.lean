module
meta import T31Reader
public import T31.RawGuards

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000
namespace T31.Search.Packed
noncomputable section

variable (t : Tables31) (s : State31) (w b x l c : Nat) (p : Move31) (A M : Nat)
theorem swapChecks (d e : Edit) (t : Tables31) (l : Nat) (u v : State31) (a : d=e) (b : u=v)
    (check : CheckedM (Sim.mk e 4294967295) t l v) : Checked d t l u := by
  rw [a,b]
  exact specialized _ _ _ _ check

theorem formEq : form t s (args w b x l c) p =
    ⟨s,w,endPlain t s (args w b x l c) p,b,Words.chosen w x,Words.hole w c⟩ := by
  unfold form
  rewrite [endRestore]
  kernel_rfl

theorem compiledLink : branch31 t s (args w b x l c) p =
    varPost t s (args w b x l c) p (endPlain t s (args w b x l c) p) (nat_lit 4294967295) :=
  (smoothEq t s (args w b x l c) p).trans (postLink _ _ _ _)
theorem allGuards : Checked (form t s (args w b x l c) p) t l (branch31 t s (args w b x l c) p) :=
  swapChecks _ _ _ _ _ _ (formEq t s w b x l c p) (compiledLink t s w b x l c p)
    (varChecked t s w b x l c p (endPlain t s (args w b x l c) p) (nat_lit 4294967295))

theorem checked (t : Tables31) (s : Run31) :
    Checked (edit t s) t (hintsOf s.tape).left (output t s) :=
  hrec (fun z => Checked (form t (beforeBranch s) z ⟨(startsOf s).active,0⟩) t z.left
    (branch31 t (beforeBranch s) z ⟨(startsOf s).active,0⟩))
    (fun _ _ _ _ _ => allGuards _ _ _ _ _ _ _ _) (hintsOf s.tape) rfl

end
end T31.Search.Packed
