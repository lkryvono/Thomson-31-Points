module
meta import T31Reader
public import T31.GeoFront

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def sideList (a b : ℕ) (p : List ℕ) := if p=[] then [] else a::b::p
variable {a b l r c h i j k : ℕ} {v : View} {T : Target} {U V L m p q : List ℕ}

theorem keepsSide (a b : ℕ) (p : List ℕ) (j : ℕ) :
    j∈sideList a b p ↔ p≠[] ∧ (j=a ∨ j=b ∨ j∈p) := by
  by_cases e : p=[] <;> simp [sideList,e]
theorem sideEdges (a b : ℕ) (p : List ℕ) (i j : ℕ) :
    (i,j)∈ring (sideList a b p) ↔ p≠[] ∧ ((i=a ∧ j=b) ∨ (i,j)∈steps b p a) := by
  by_cases e : p=[] <;> simp [sideList,e,ring,steps]
theorem sideSimple (d : (a::b::p).Nodup) : (sideList a b p).Nodup := by
  unfold sideList
  split
  · exact .nil
  exact d

theorem walkSkip {a b c i j : ℕ} (p : List ℕ)
    (ab : a≠b) (ca : c≠a) (cb : c≠b) (ap : a∉p) (bp : b∉p) (cp : c∉p) :
    ((i,j)∈steps b p c ∧ ¬triple a b c i j) ↔ p≠[] ∧ (i,j)∈steps b p c := by
  constructor
  · rintro ⟨h,no⟩
    refine ⟨?_,h⟩
    rintro rfl
    simp [steps] at h
    exact no (.inr (.inl ⟨h.1.symm,h.2.symm⟩))
  · rintro ⟨e,h⟩
    obtain ⟨hi,hj⟩ := stepsEnds h
    refine ⟨h,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · grind
    · cases p with
      | nil => exact e rfl
      | cons x xs =>
        simp only [steps,List.mem_cons,Prod.mk.injEq] at h
        rcases h with h|h
        · exact cp (by simp [h.2])
        · have := (stepsEnds h).1
          simp only [List.mem_cons,not_or] at bp
          grind
    · grind

theorem walkBack {a b c i j : ℕ} (q : List ℕ)
    (ab : a≠b) (ca : c≠a) (cb : c≠b) (aq : a∉q) (bq : b∉q) (cq : c∉q) :
    ((i,j)∈steps c q a ∧ ¬triple a b c i j) ↔ q≠[] ∧ (i,j)∈steps c q a := by
  have rot : triple a b c i j ↔ triple b c a i j := by unfold triple;tauto
  rw [rot]
  exact walkSkip q (Ne.symm cb) ab (Ne.symm ca) bq cq aq

theorem Tips.oldTrace (f : Tips v a b l r c h) (s : Rings v) (old : c<v.n)
    (nd : (a::b::(p++c::q)).Nodup)
    (mem : ∀ j, v.hole h j ↔ j∈a::b::(p++c::q))
    (st : ∀ i j, (i,j)∈ring (a::b::(p++c::q)) ↔ v.hole h i ∧ v.hole h j ∧ rim v i j) :
    ∃ U V, Trace v a b l r c h U V := by
  have ab := f.ne
  have ca := f.ca
  have cb := f.cb
  have ⟨an,bn⟩ := List.nodup_cons.mp nd
  have ⟨bn',mn⟩ := List.nodup_cons.mp bn
  have ⟨pn,qn,ds⟩ := List.nodup_append.mp mn
  have cp : c∉p := fun h => ds c h c (List.mem_cons_self ..) rfl
  have cq : c∉q := (List.nodup_cons.mp qn).1
  have ap : a∉p := fun h => an (by simp [h])
  have bp : b∉p := fun h => bn' (by simp [h])
  have bq : b∉q := fun h => bn' (by simp [h])
  have aq : a∉q := fun h => an (by simp [h])
  obtain ⟨cr,cl⟩ := f.gaps p q nd st
  have lr : l=r ↔ p=[] ∧ q=[] := by
    constructor
    · intro e
      exact ⟨cr.mp ((f.triang e).trans e),cl.mp (f.triang e)⟩
    · intro e
      exact (cl.mpr e.2).symm.trans (cr.mpr e.1)
  have simpleL : (sideList a c q).Nodup :=
    sideSimple (List.nodup_cons.mpr ⟨by simp [Ne.symm ca,aq],qn⟩)
  have simpleR : (sideList c b p).Nodup :=
    sideSimple (List.nodup_cons.mpr ⟨by simp [cb,cp],List.nodup_cons.mpr ⟨bp,pn⟩⟩)
  have arcs (j : ℕ) : j∈sideList a c q ∨ j∈sideList c b p ↔ sameArc v a b l r c h j ∧ l≠r := by
    rw [keepsSide,keepsSide,sameArc,mem,cl,cr,show (l≠r) ↔ ¬(p=[] ∧ q=[]) from not_congr lr]
    simp only [List.mem_cons,List.mem_append]
    have np : p=[] → j∉p := by rintro rfl; simp
    have nq : q=[] → j∉q := by rintro rfl; simp
    grind
  have walk (i j) : front v a b c i j ↔ unchanged v h i j ∨
      (i,j)∈ring (sideList a c q) ∨ (i,j)∈ring (sideList c b p) := by
    rw [f.form s st,sideEdges,sideEdges,ring,steps,steps_append,List.mem_cons,
      List.mem_append,Prod.mk.injEq,or_and_right,or_and_right,
      walkSkip p ab ca cb ap bp cp,walkBack q ab ca cb aq bq cq]
    have n : i=a ∧ j=b → triple a b c i j := fun z => .inl ⟨z.1.symm,z.2.symm⟩
    unfold Ne
    rw [cl,cr]
    grind
  by_cases qe : q=[]
  · refine ⟨sideList c b p,sideList a c q,⟨simpleR,simpleL⟩,fun j => or_comm.trans (arcs j),
      ?_,fun z => (z.1 (cl.mpr qe)).elim,fun _ => if_pos qe⟩
    intro i j
    rw [walk,or_comm (a:=(i,j)∈ring (sideList a c q))]
  refine ⟨_,_,⟨simpleL,simpleR⟩,arcs,walk,?_,?_⟩
  · intro z
    exact ⟨q,p,if_neg qe,if_neg (mt cr.mpr z.2.1)⟩
  · intro z
    exact if_pos (by by_contra e;exact z ⟨mt cl.mp qe,mt cr.mp e,ne_of_lt old⟩)

theorem Tips.trace (f : Tips v a b l r c h) (s : Rings v) (R : Real T v) :
    ∃ U V, Trace v a b l r c h U V := by
  obtain ⟨m,nd,mem,st⟩ := (s.cycles h).rotate f.bd.first f.bd.last ⟨f.bd.base,f.bd.reverse⟩ f.ne
  rcases f.whereC with ⟨old,ch⟩|new
  · have cm := (mem c).mp ch
    simp only [List.mem_cons,f.ca,f.cb,false_or] at cm
    obtain ⟨p,q,rfl⟩ := List.append_of_mem cm
    exact f.oldTrace s old nd mem st
  · exact ⟨_,_,f.freshTrace s (fun ch => (ne_of_lt (s.low R ch)) new) new nd mem st⟩

theorem Trace.remains (d : Trace v a b l r c h U V) (q : front v a b c i j) :
    Remains v a b l r c h i ∧ Remains v a b l r c h j := by
  rcases (d.boundary i j).mp q with ⟨k,kh,ik,jk,_⟩|e|e
  · exact ⟨.inl ⟨k,kh,ik⟩,.inl ⟨k,kh,jk⟩⟩
  · exact ⟨.inr ((d.unionH i).mp (.inl (ring_fst_mem e))),
      .inr ((d.unionH j).mp (.inl (ring_snd e)))⟩
  · exact ⟨.inr ((d.unionH i).mp (.inr (ring_fst_mem e))),
      .inr ((d.unionH j).mp (.inr (ring_snd e)))⟩

end
end T31.Search.Surface
