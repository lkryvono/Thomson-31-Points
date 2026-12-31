module
meta import T31Reader
public import T31.Candidates
public import T31.Options
public import T31.Touch
public import T31.GateGuard

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

def Compiled (t : Tables31) (s : State31) (h : Hints31) (p : Move31) :=
  let d := form t s h p
  Small d.w d.a ∧ Small d.w d.b ∧ Small d.w h.left ∧
  d.D 8 = d.L8 t ∧ options31 t s h p = d.options t

theorem hrec (P : Hints31 → Prop) (q : ∀ w b x l c, P (args w b x l c))
    (h : Hints31) (one : h.one=ones31 h.width) : P h := by
  obtain ⟨w,o,b,x,l,c⟩ := h
  change o=ones31 w at one
  subst o
  exact q _ _ _ _ _

theorem compiled (t : Tables31) (s : State31) (h : Hints31) (p : Move31)
    (one : h.one=ones31 h.width) (ok : (branch31 t s h p).bad=0) : Compiled t s h p := by
  revert ok
  refine hrec (fun z => (branch31 t s z p).bad = 0 → Compiled t s z p) ?_ h one
  intro w b x l c e
  have sm := baseLow t s w b x l c p e
  exact ⟨sm.1,sm.2.1,sm.2.2,eightEq t s w b x l c p e,optionsRaw t s w b x l c p⟩

variable {t : Tables31} {s : Run31} {v : View} {T : Target} {i a b l r c h : Nat}

theorem anchorInside (ok : (output t s).bad = 0) (live : Live (startsOf s).active i) :
    i < (hintsOf s.tape).width := by
  let z := hintsOf s.tape
  have C : Controls t (beforeBranch s) z ⟨(startsOf s).active,0⟩ := controls_ok _ _ _ _ rfl ok
  have here : Live (beforeBranch s).active i ∧ Same (startsOf s) i (beforeBranch s) i :=
    fill_fixed (startsOf s) (Words.rep z.width) (spreadCount s.tape) i live
  exact inside (show Live (Words.rep z.width) i from C.active ▸ here.1)

theorem legalPacked (p : Profile t) (ok : (output t s).bad = 0)
    (live : Live (startsOf s).active i) (R : Real T v) (occ : Occupied v)
    (E : Encoded t (payload (beforeBranch s) i) v) (edge : AtEdge v (edge t s i) a b l r h)
    (co : Corners T v a b l r c h) : allowedAt t s i c := by
  have hi := anchorInside ok live
  have f := getFrame (s:=s) (t:=t) hi E edge co
  have u := compiled t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ rfl ok
  have z : Valid (edit t s) i t v T := ⟨p,occ,E,R,hi,reset ok,u.2.2.2.1⟩
  have q := z.optionsAt f u.1 u.2.1 co
  exact Eq.mp (congrArg (fun x => bit x i c = true) u.2.2.2.2.symm) q

def Turn (t : Tables31) (P : Meaning) (R : Compatible) (s : Run31) :=
  ∀ i, Live (startsOf s).active i → P (payload (beforeBranch s) i) →
    ∃ c T v a b l r h, R (payload (beforeBranch s) i) (edge t s i) c ∧
      Real T v ∧ Occupied v ∧ Encoded t (payload (beforeBranch s) i) v ∧
      AtEdge v (edge t s i) a b l r h ∧ Corners T v a b l r c h

theorem candidate {P : Meaning} {R : Compatible} (p : Profile t) (ok : (output t s).bad = 0)
    (turn : Turn t P R s) : Candidate P R t s := by
  intro i live par
  obtain ⟨c,T,v,a,b,l,r,h,ext,real,occ,E,atE,co⟩ := turn i live par
  exact ⟨c,co.corner.1,ext,legalPacked p ok live real occ E atE co⟩
end
end T31.Search.Packed
