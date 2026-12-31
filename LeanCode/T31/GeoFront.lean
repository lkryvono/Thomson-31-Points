module
meta import T31Reader
public import T31.GeoRim

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def unchanged (v : View) (h i j : ℕ) :=
  ∃ k, k≠h ∧ v.hole k i ∧ v.hole k j ∧ rim v i j

structure Trace (v : View) (a b l r c h : ℕ) (U V : List ℕ) : Prop where
  clean : U.Nodup ∧ V.Nodup
  unionH : ∀ j, j∈U ∨ j∈V ↔ sameArc v a b l r c h j ∧ l≠r
  boundary : ∀ i j, front v a b c i j ↔ unchanged v h i j ∨ (i,j)∈ring U ∨ (i,j)∈ring V
  split : SplitCase v l r c → ∃ xs ys, U=a::c::xs ∧ V=c::b::ys
  single : ¬SplitCase v l r c → V=[]

variable {a b l r c h i j k : ℕ} {v : View} {T : Target} {U V L m : List ℕ}

theorem Tips.raw (f : Tips v a b l r c h) (i j : ℕ) :
    front v a b c i j ↔
      (rim v i j ∧ ¬triple a b c i j) ∨ (a=i ∧ c=j ∧ c≠l) ∨ (c=i ∧ b=j ∧ c≠r) := by
  have ba := f.bd.base
  have ab := f.ne
  have ca := f.ca
  have cb := f.cb
  have fa := f.freeA
  have fb := f.freeB
  have ac := f.acOld
  have bc := f.bcOld
  unfold View.adj at ac bc
  unfold front rim triple putDart
  grind

theorem Tips.stay (f : Tips v a b l r c h) (s : Rings v) (q : unchanged v h i j) :
    rim v i j ∧ ¬triple a b c i j := by
  obtain ⟨k,kh,ik,jk,d⟩ := q
  refine ⟨d,?_⟩
  have ah := f.bd.first
  have bh := f.bd.last
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact f.ne (s.separate _ _ _ _ kh ik ah jk bh)
  · have cr := f.bcOld.mp (.inr d.1)
    exact f.cb (s.separate _ _ _ _ kh jk (((f.bd.right _).mp cr).1) ik bh)
  · have cl := f.acOld.mp (.inl d.1)
    exact f.ca (s.separate _ _ _ _ kh ik (((f.bd.left _).mp cl).1) jk ah)

theorem Tips.form (f : Tips v a b l r c h) (s : Rings v)
    (st : ∀ i j, (i,j)∈ring L ↔ v.hole h i ∧ v.hole h j ∧ rim v i j)
    (i j : ℕ) :
    front v a b c i j ↔ unchanged v h i j ∨
      ((i,j)∈ring L ∧ ¬triple a b c i j) ∨ (a=i ∧ c=j ∧ c≠l) ∨ (c=i ∧ b=j ∧ c≠r) := by
  rw [f.raw,st]
  constructor
  · rintro (⟨d,n⟩|q)
    · obtain ⟨k,ki,kj⟩ := s.cover _ _ d
      by_cases kh : k=h
      · subst k
        exact .inr (.inl ⟨⟨ki,kj,d⟩,n⟩)
      exact .inl ⟨k,kh,ki,kj,d⟩
    exact .inr (.inr q)
  · rintro (old|⟨⟨_,_,d⟩,n⟩|q)
    · exact .inl (f.stay s old)
    · exact .inl ⟨d,n⟩
    · exact .inr q

theorem stepsEnds (d : (i,j)∈steps a m b) :
    (i=a ∨ i∈m) ∧ (j=b ∨ j∈m) := by
  have h := List.mem_map_of_mem (f:=Prod.fst) d
  have q := List.mem_map_of_mem (f:=Prod.snd) d
  rw [steps_fst] at h
  rw [steps_snd] at q
  exact ⟨List.mem_cons.mp h, by simpa [or_comm] using q⟩

theorem stepsSole (nd : (a::m).Nodup) : (a,b)∈steps a m b → b∉m → m=[] := by
  cases m with
  | nil => simp
  | cons u m =>
    intro d n
    have e : b=u := steps_unique nd d (List.mem_cons_self ..)
    exact (n (by simp [e])).elim

theorem Tips.rimTouch (f : Tips v a b l r c h) :
    (v.hole h l ∧ rim v l a) ∧ (v.hole h r ∧ rim v b r) :=
  ⟨(f.bd.left l).mp rfl,(f.bd.right r).mp rfl⟩

theorem Tips.freshTrace (f : Tips v a b l r c h) (s : Rings v) (fresh : ¬v.hole h c)
    (birth : c=v.n) (nd : (a::b::m).Nodup)
    (mem : ∀ j, v.hole h j ↔ j∈a::b::m)
    (st : ∀ i j, (i,j)∈ring (a::b::m) ↔ v.hole h i ∧ v.hole h j ∧ rim v i j) :
    Trace v a b l r c h (a::c::b::m) [] := by
  have cl : c≠l := fun q => fresh (q.symm ▸ f.rimTouch.1.1)
  have cr : c≠r := fun q => fresh (q.symm ▸ f.rimTouch.2.1)
  have lr : l≠r := fun q => cl (f.triang q)
  have cm : c∉m := fun q => fresh ((mem c).mpr (by simp [q]))
  obtain ⟨an,bn⟩ := List.nodup_cons.mp nd
  have na : a∉m := fun e => an (by simp [e])
  have ca := f.ca
  have cb := f.cb
  have ab := f.ne
  refine ⟨⟨?_,by simp⟩,?_,?_,fun q => (q.2.2 birth).elim,fun _ => rfl⟩
  · exact List.nodup_cons.mpr ⟨fun p => (List.mem_cons.mp p).elim (Ne.symm ca) an,
      List.nodup_cons.mpr ⟨by simp [cb,cm],bn⟩⟩
  · intro j
    simp [sameArc,cl,cr,lr,mem,eq_comm]
    tauto
  intro i j
  rw [f.form s st]
  have no (q : (i,j)∈steps b m a) : ¬triple a b c i j := by
    obtain ⟨e,g⟩ := stepsEnds q
    unfold triple
    grind
  simp only [ring,steps,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  unfold triple at no ⊢
  grind

theorem Tips.gaps (f : Tips v a b l r c h) (p q : List ℕ)
    (nd : (a::b::(p++c::q)).Nodup)
    (st : ∀ i j, (i,j)∈ring (a::b::(p++c::q)) ↔ v.hole h i ∧ v.hole h j ∧ rim v i j) :
    (c=r ↔ p=[]) ∧ (c=l ↔ q=[]) := by
  have ab := f.ne
  have ca := f.ca
  have cb := f.cb
  have step (i j : ℕ) : (i,j)∈ring (a::b::(p++c::q)) ↔
      (i=a ∧ j=b) ∨ (i,j)∈steps b p c ∨ (i,j)∈steps c q a := by
    rw [ring,steps,steps_append,List.mem_cons,List.mem_append,Prod.mk.injEq]
  have ⟨an,bn⟩ := List.nodup_cons.mp nd
  have ⟨bn',mn⟩ := List.nodup_cons.mp bn
  have ⟨pn,qn,ds⟩ := List.nodup_append.mp mn
  have np : c∉p := fun h => ds c h c (List.mem_cons_self ..) rfl
  have nq : c∉q := (List.nodup_cons.mp qn).1
  have ap : a∉p := fun h => an (by simp [h])
  have bq : b∉q := fun h => bn' (by simp [h])
  have ndp : (b::p).Nodup := List.nodup_cons.mpr ⟨fun h => bn' (by simp [h]),pn⟩
  have ndq : (c::q).Nodup := qn
  have aq : a∉q := fun h => an (by simp [h])
  constructor
  · have key : c=r ↔ (b,c)∈ring (a::b::(p++c::q)) := by
      rw [st,f.bd.right]
      exact ⟨fun z => ⟨f.bd.last,z⟩,fun z => z.2⟩
    rw [key,step]
    constructor
    · rintro (u|e|e)
      · omega
      · exact stepsSole ndp e np
      · have := (stepsEnds e).1
        grind
    · rintro rfl
      exact .inr (.inl (List.mem_cons_self ..))
  · have key : c=l ↔ (c,a)∈ring (a::b::(p++c::q)) := by
      rw [st,f.bd.left]
      exact ⟨fun p => ⟨p.1,f.bd.first,p.2⟩,fun p => ⟨p.1,p.2.2⟩⟩
    rw [key,step]
    constructor
    · rintro (u|e|e)
      · omega
      · have := (stepsEnds e).2
        grind
      · exact stepsSole ndq e aq
    · rintro rfl
      exact .inr (.inr (List.mem_cons_self ..))

end
end T31.Search.Surface
