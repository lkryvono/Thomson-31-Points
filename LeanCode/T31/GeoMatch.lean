module
meta import T31Reader
public import T31.GeoTrace

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

variable {a b l r c h x y i j k : ℕ} {v : View} {T : Target} {U V m : List ℕ}
    {L P : ℕ → Prop} {D : ℕ → ℕ → Prop}

theorem notOn : c∉x::m ↔ c≠x ∧ c∉m := by simp

theorem walkFwd (no : c∉x::m) (start : P x)
    (all : ∀ i j, (i,j)∈steps x m y → i≠c → j≠c → P i → P j) :
    ∀ j∈m, P j := by
  induction m generalizing x with
  | nil => simp
  | cons u m ih =>
    have xu := (notOn.mp no)
    have um := notOn.mp xu.2
    have hu := all x u (List.mem_cons_self ..) (Ne.symm xu.1) (Ne.symm um.1) start
    have step := ih xu.2 hu (fun i j e => all i j (List.mem_cons_of_mem _ e))
    exact fun j p => (List.mem_cons.mp p).elim (fun e => e.symm ▸ hu) (step j)

theorem walkRev (no : c∉y::m) (last : P y)
    (all : ∀ i j, (i,j)∈steps x m y → i≠c → j≠c → P j → P i) :
    ∀ j∈m, P j := by
  induction m generalizing x with
  | nil => simp
  | cons u m ih =>
    have yn := notOn.mp no
    have un := notOn.mp yn.2
    have s := ih (x:=u) (notOn.mpr ⟨yn.1,un.2⟩)
      (fun i j e => all i j (List.mem_cons_of_mem _ e))
    have hu : P u := by
      cases m with
      | nil =>
        exact all u y (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Ne.symm un.1) (Ne.symm yn.1) last
      | cons w m =>
        exact all u w (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          (Ne.symm un.1) (Ne.symm (notOn.mp un.2).1) (s w (List.mem_cons_self ..))
    exact fun j p => (List.mem_cons.mp p).elim (fun e => e.symm ▸ hu) (s j)

theorem Trace.matches (tr : Trace v a b l r c h U V) (f : Tips v a b l r c h)
    (suit : Suitable v a b l r c h L) :
    (∀ j, firstArc v a b l r c h L j ↔ j∈U) ∧
    (∀ j, SplitCase v l r c ∧ otherArc v c h L j ↔ j∈V) := by
  by_cases sc : SplitCase v l r c
  · have lr : l≠r := fun e => sc.1 (f.triang e)
    have ch : v.hole h c := (f.whereC.resolve_right sc.2.2).2
    obtain ⟨xs,ys,hu,hv⟩ := tr.split sc
    subst U V
    let R := otherArc v c h L
    obtain ⟨sets,meet,la,rb,_,_,cross,_⟩ := suit.split sc
    have head : L c ∧ R c := (meet c).mpr rfl
    have away (i j) (p : front v a b c i j) (ic : i≠c) (jc : j≠c) (li : L j) (ri : R i) :
        False := p.2 ((cross j i li jc ri ic).mp p.1)
    have covered (j) (q : j∈a::c::xs ∨ j∈c::b::ys) : v.hole h j :=
      ((tr.unionH j).mp q).1.elim (fun p => p.1) (fun e => e ▸ ch)
    have left (i j) (p : (i,j)∈steps c xs a) (ic : i≠c) (jc : j≠c) (lj : L j) : L i := by
      have e : (i,j)∈ring (a::c::xs) := List.mem_cons_of_mem _ p
      have edge := (tr.boundary i j).mpr (.inr (.inl e))
      exact ((sets i).mp (covered i (.inl (ring_fst_mem e)))).resolve_right (away i j edge ic jc lj)
    have right (i j) (p : (i,j)∈steps b ys c) (ic : i≠c) (jc : j≠c) (ri : R i) : R j := by
      have e : (i,j)∈ring (c::b::ys) := List.mem_cons_of_mem _ p
      have edge := (tr.boundary i j).mpr (.inr (.inr e))
      exact ((sets j).mp (covered j (.inr (ring_snd e)))).resolve_left (fun lj => away i j edge ic jc lj ri)
    have no : c∉a::xs := notOn.mpr
      ⟨f.ca,(List.nodup_cons.mp (List.nodup_cons.mp tr.clean.1).2).1⟩
    have ls := walkRev no la left
    have rs := walkFwd (List.nodup_cons.mp tr.clean.2).1 rb right
    have left' (j) (p : j∈a::c::xs) : L j := by
      simp only [List.mem_cons] at p
      rcases p with rfl|rfl|p
      · exact la
      · exact head.1
      exact ls _ p
    have right' (j) (p : j∈c::b::ys) : R j := by
      simp only [List.mem_cons] at p
      rcases p with rfl|rfl|p
      · exact head.2
      · exact rb
      exact rs _ p
    have union (j) (q : L j ∨ R j) : j∈a::c::xs ∨ j∈c::b::ys :=
      (tr.unionH j).mpr ⟨.inl ⟨(sets j).mpr q,by have := sc.2.1; have := sc.1;tauto⟩,lr⟩
    constructor
    · intro j
      rw [firstArc,if_pos sc,and_iff_left lr]
      refine ⟨fun p => ?_,left' j⟩
      rcases union j (.inl p) with e|e
      · exact e
      · rw [←(meet j).mp ⟨p,right' _ e⟩]
        simp
    · intro j
      rw [and_iff_right sc]
      refine ⟨fun p => ?_,right' j⟩
      rcases union j (.inr p) with e|e
      · rw [←(meet j).mp ⟨left' _ e,p⟩]
        simp
      exact e
  have empty := tr.single sc
  constructor
  · intro j
    rw [firstArc,if_neg sc,←tr.unionH,empty]
    simp
  · intro j
    simp [sc,empty]

theorem Trace.inter (tr : Trace v a b l r c h U V) (f : Tips v a b l r c h)
    (suit : Suitable v a b l r c h L) (u : j∈U) (w : j∈V) : c=j := by
  obtain ⟨e,g⟩ := tr.matches f suit
  obtain ⟨sc,rr⟩ := (g j).mpr w
  have ll := ((e j).mpr u).1
  rw [if_pos sc] at ll
  exact ((suit.split sc).2.1 j).mp ⟨ll,rr⟩

end
end T31.Search.Surface
