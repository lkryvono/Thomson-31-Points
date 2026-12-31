module
public import T31.Pilot.RimTurn
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

def shifted (u : Nat → T31.Label) (n k : Nat) (r : Bool) (j : Nat) :=
  u ((k+(bif r then n-j%n else j%n))%n)

variable {Y : Config} {A : Faceted Y} {i : T31.Label} {u : Nat → T31.Label}

private theorem unique (n k : Nat) (r : Bool) (j l : Nat) (hj : j<n) (hl : l<n)
    (e : (k+(bif r then n-j else j))%n=(k+(bif r then n-l else l))%n) : j=l := by
  cases r
  · have eq : Nat.ModEq n (k+j) (k+l) := e
    exact (Nat.ModEq.add_left_cancel' k eq).eq_of_lt_of_lt hj hl
  · have eq : Nat.ModEq n (k+(n-j)) (k+(n-l)) := e
    have d := (Nat.ModEq.add_left_cancel' k eq).add_right (j+l)
    rw [show n-j+(j+l)=n+l by omega,show n-l+(j+l)=n+j by omega] at d
    exact ((Nat.ModEq.add_left_cancel' n d).eq_of_lt_of_lt hl hj).symm

private theorem initEq (n j k : Nat) (r : Bool) (b : j≤n) :
    (k+(bif r then n-j%n else j%n))%n = (k+(bif r then n-j else j))%n := by
  rcases Nat.lt_or_eq_of_le b with b|b
  · rw [Nat.mod_eq_of_lt b]
  · subst j
    cases r <;> simp only [cond_true,cond_false,Nat.mod_self,Nat.sub_zero,Nat.sub_self,Nat.add_zero,Nat.add_mod_right]

private theorem atStep (w : Wheel A i u) (k : Nat) (r : Bool) (j : Nat) (b : j ≤ deg A i) :
    shifted u (deg A i) k r j=u (k+(bif r then deg A i-j else j)) :=
  (congrArg u (initEq _ _ _ _ b)).trans (w.wrap _)

private theorem links (w : Wheel A i u) (k : Nat) (r : Bool) (j : Nat) (b : j<deg A i) :
    let v := shifted u (deg A i) k r
    turn A i r (v j) = v (j+1) ∧ turn A i (!r) (v (j+1)) = v j := by
  dsimp only
  rw [atStep w k r j b.le,atStep w k r (j+1) b]
  cases r
  · simp only [cond_false, Nat.add_assoc]
    exact ⟨w.next _,w.back _⟩
  · simp only [cond_true]
    rw [show k+(deg A i-j)=k+(deg A i-(j+1))+1 by omega]
    exact ⟨w.back _,w.next _⟩

theorem rotated (w : Wheel A i u) (k : Nat) (r : Bool) :
    Tour A i r (shifted u (deg A i) k r) := by
  let n := deg A i
  let v := shifted u n k r
  have wrap (j : Nat) : v (j%n)=v j := by simp only [v,shifted,Nat.mod_mod]
  have positive : 0<n := by
    have a := w.edge 0
    exact card_pos.mpr ⟨_,(A.neighbor_iff ..).mpr a⟩
  have step (j : Nat) : turn A i r (v j) = v (j+1) ∧ turn A i (!r) (v (j+1)) = v j := by
    have h : turn A i r (v (j%n)) = v (j%n+1) ∧ turn A i (!r) (v (j%n+1)) = v (j%n) := links w k r _ (Nat.mod_lt j positive)
    have q : v (j%n+1) = v (j+1) :=
      (wrap _).symm.trans ((congrArg v (Nat.mod_add_mod j n 1)).trans (wrap _))
    rw [wrap,q] at h
    exact h
  have edge (j : Nat) : A.Edge i (v j) := w.edge _
  refine ⟨edge,fun j => (step j).1,fun j => (step j).2,wrap,?_⟩
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    exact (A.neighbor_iff ..).mpr (edge l)
  · rw [card_image_of_injOn,card_range]
    · exact le_rfl
    · intro j hj l hl e
      have bj : j<n := mem_range.mp hj
      have bl : l<n := mem_range.mp hl
      change v j=v l at e
      simp only [v,shifted,Nat.mod_eq_of_lt bj,Nat.mod_eq_of_lt bl] at e
      exact unique n k r j l bj bl (w.inj (mem_range.mpr (Nat.mod_lt _ positive))
        (mem_range.mpr (Nat.mod_lt _ positive)) e)

end T31.Search.Surface.Invoice
end
