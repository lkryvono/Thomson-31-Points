module
meta import T31Reader
public import T31.StarTrail

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {a : Job} {k i : Nat}

theorem suffix (C : Sound a) (n : Nat) (h : Interval a k i) (le : a.w≤i+n) :
    ∃ (cs : List Nat) (pos : Nat → Nat), cs.Nodup ∧
      (∀ j∈cs, Entry a k (pos j) j ∧ bit a.todo i j=true) ∧
      credit a.fee k + 10000000 < credit a.fee i + (cs.map (fun j => lane a.fee (pos j))).sum := by
  induction n generalizing i with
  | zero => have := h.width; omega
  | succ n ih =>
    obtain ⟨c,e,p⟩ := C.pick h
    by_cases q : lane a.rest i=0
    · have yes := C.atEnd h.live h.start h.width q
      rw [credit] at yes
      refine ⟨[c],fun _ => i,by simp,?_,by simpa using yes⟩
      intro j hj
      rw [List.mem_singleton.mp hj]
      exact ⟨e,p⟩
    obtain ⟨next,eq⟩ := C.advance h q
    obtain ⟨cs,pos,nd,ok,more⟩ := ih next (by omega)
    have each (j : Nat) (hj : j∈cs) :
        Entry a k (pos j) j ∧ bit a.todo i j=true ∧ j≠c := by
      obtain ⟨r,t⟩ := ok j hj
      have j32 : j<32 := by have := r.lt;omega
      rw [←laneBit _ _ j32,eq,laneBit _ _ j32] at t
      exact ⟨r,C.shrink e r.lt t⟩
    let pos' := fun j => if j=c then i else pos j
    have same (j) (hj : j∈cs) : pos' j=pos j := if_neg (each j hj).2.2
    have new : pos' c=i := if_pos rfl
    have old : cs.map (fun j => lane a.fee (pos' j))=cs.map (fun j => lane a.fee (pos j)) :=
      List.map_congr_left (fun j hj => congrArg (lane a.fee) (same j hj))
    refine ⟨c::cs,pos',List.nodup_cons.mpr ⟨fun z => (each c z).2.2 rfl,nd⟩,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|u
      · rw [new]
        exact ⟨e,p⟩
      · rw [same _ u]
        exact ⟨(each _ u).1,(each _ u).2.1⟩
    · rw [List.map_cons,new,old,List.sum_cons,←Nat.add_assoc]
      exact more

theorem amounts (C : Sound a) (h : Live a.heads k) :
    ∃ (cs : List Nat) (pos : Nat → Nat), cs.Nodup ∧ (∀ j∈cs, Entry a k (pos j) j) ∧
      10000000 < (cs.map (fun j => lane a.fee (pos j))).sum := by
  have hi : k<a.w := by
    apply Nat.lt_of_not_ge
    intro no
    have wrong := h 0 (by decide)
    rw [←C.starts,noHigh (Sound.fitHead a) (by omega)] at wrong
    contradiction
  have first : Interval a k k := ⟨h,Nat.le_refl k,hi,by intros;omega⟩
  obtain ⟨cs,pos,nd,pay,gt⟩ := suffix C a.w first (by omega)
  exact ⟨cs,pos,nd,fun j hj => (pay _ hj).1,Nat.lt_of_add_lt_add_left gt⟩
end
end T31.Search.Packed.Star
