module
meta import T31Reader
public import T31.Store
public import T31.EdgeRead
public import T31.Survive
public import T31.CapacityAll

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

abbrev Family := Target → View → Prop
-- Only scalar assertions. Unknown vertices may be permuted at each turn.
structure Atlas (t : Tables31) (Ω : Family) : Prop where
  turn : ∀ {T v a b l r h}, Ω T v → Proper T t v → Boundary v a b l r h →
    ∃ U c, Ω U v ∧ Proper U t v ∧ ExactTarget U ∧ Corners U v a b l r c h ∧
        Finished U v a b l r c h ∧ Unfinished v a b l r c h
  extend : ∀ {T v a b l r c h L lab cap}, Ω T v → Proper T t v → Boundary v a b l r h →
    Corners T v a b l r c h → Suitable v a b l r c h L →
    Proper T t (addView t v a b l r c h L lab cap) → Ω T (addView t v a b l r c h L lab cap)

def Models (t : Tables31) (Ω : Family) : Meaning :=
  fun p => ∃ T v, Ω T v ∧ Proper T t v ∧ Encoded t p v ∧ CapInside p v

def Takes (t : Tables31) (Ω : Family) : Compatible :=
  fun p e c => ∃ T v a b l r h, Ω T v ∧ Proper T t v ∧ ExactTarget T ∧ Encoded t p v ∧
    CapInside p v ∧ AtEdge v e a b l r h ∧ Boundary v a b l r h ∧ Corners T v a b l r c h ∧
    Finished T v a b l r c h ∧ Unfinished v a b l r c h

variable {t : Tables31} {s : Run31} {Ω : Family}
namespace Atlas
variable (atlas : Atlas t Ω)
include atlas

theorem turnAt (ok : (output t s).bad=0) :
    Turn t (Models t Ω) (Takes t Ω) s := by
  rintro i active ⟨T,v,incl,p,e,cap⟩
  have hi := anchorInside ok active
  have u := compiled t (beforeBranch s) (hintsOf s.tape) ⟨(startsOf s).active,0⟩ rfl ok
  obtain ⟨a,b,l,r,h,ed,bnd⟩ := readEdge (d:=edit t s) (x:=(hintsOf s.tape).code)
    e hi (((checked t s).2 ok).1) u.1 u.2.1 rfl (reset ok)
  obtain ⟨U,c,inc,q,et,co,fin,tail⟩ := atlas.turn incl p bnd
  exact ⟨c,U,v,a,b,l,r,h,⟨U,v,a,b,l,r,h,inc,q,et,e,cap,ed,bnd,co,fin,tail⟩,
    q.real,q.occ,e,ed,co⟩

theorem chooses (ok : (output t s).bad=0) :
    Candidate (Models t Ω) (Takes t Ω) t s := by
  intro i live par
  obtain ⟨T,v,_,p,_⟩ := (id par)
  exact candidate p.profile.prof ok (atlas.turnAt ok) i live par

theorem applies (ok : (output t s).bad=0) (tidy : Tidy s.frontier) :
    ApplyOne (Models t Ω) (Takes t Ω) t s := by
  rintro i c hi hc _ ⟨T,v,a,b,l,r,h,inc,p,et,e,cap,ed,bnd,co,fin,tail⟩ pick
  let d := edit t s
  let z := hintsOf s.tape
  have u := compiled t (beforeBranch s) z ⟨(startsOf s).active,0⟩ rfl ok
  have fr := getFrame (s:=s) (t:=t) hi e ed co
  have va : Valid d i t v T := ⟨p.profile.prof,p.occ,e,p.real,hi,reset ok,u.2.2.2.1⟩
  have f : Visit d i t v T a b l r c h :=
    { va,fr with
      co := co, proper := p, smallA := u.1, smallB := u.2.1,
      smallC := (clearC ok).small _, picked := childPoint ok hi hc pick }
  have td : Tidy d.s := Tidy.before (r:=s) tidy
  have sh : Small d.w d.h := (holesPoint hi z.code).1
  have live := f.survives td fin tail
  have suit := f.suitable live (((checked t s).2 ok).2) td sh u.2.2.1
  have q := f.postProper (m:=z.left) et fin cap
  have qu := putSig t (beforeBranch s) z ⟨(startsOf s).active,0⟩ rfl
  have px := postOutput t s
  have enc := f.postEncoded fin td sh qu (checked t s).1 px
  exact ⟨⟨T,child d i t v T a b l r c h z.left,
    atlas.extend inc p bnd co suit q,q,enc,f.postCaps fin px⟩,deliver f.hi live px⟩
end Atlas
end
end T31.Search.Packed
