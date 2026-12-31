module
public import T31.AggStep

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

variable {f g h : Row} {cp : CP} {ep : EP} {i m : ℕ} {v : Slots} {s : Matrix} {a : Tests}

theorem init_compiled (f g h : Row) (cp : CP) (ep : EP) (i : ℕ) :
    Compiled f g h cp ep i nil4 never emptyM :=
  ⟨init_stack _,fun _ _ u => by cases u⟩

theorem compile_more (cf : Columns cp.nl f) (cg : Columns cp.nl g) (ch : Columns cp.nl h)
    (small : Small6 (proj ep m))
    (ok : Compiled f g h cp ep i v a s) (hm : m < cp.ns) (j : atN (projR cp m) 2 12 = i)
    (safe : selectK (rep 128 cp.nl) (f 0) (atN (projR cp m) 24 0) &&& v.used = 0) :
    let b := selects f (atN (projR cp m) 24 0)
    let t := tab f g h (proj ep m) (projR cp m >>> 48)
    Compiled f g h cp ep i (nextStack (rep 128 cp.nl) f g h cp ep m v) (combine a b) (insertM b s t) := by
  intro b t
  have x := select_column cf (lt_trans (fetch_lt (projR cp m) 24 0) (by decide : (2:ℕ)^24<2^25))
  rw [x,ok.1.used] at safe
  have d := empty_slots safe
  unfold nextStack
  rw [x]
  refine ⟨more_stack ok.1 (ticket cf cg ch small (projR cp m >>> 48)) d,?_⟩
  intro r hr hb
  cases k : b r
  · have u : a r = true := by simpa [combine,k] using hb
    simpa [insertM,k] using ok.2 _ hr u
  have eq : Slice f r 0 = atN (projR cp m) 24 0 := of_decide_eq_true k
  exact ⟨m,hm,j,eq,by simp [insertM,k,t]⟩

theorem agg_aux {go : Slots → Bool}
    (cf : Columns cp.nl f) (cg : Columns cp.nl g) (ch : Columns cp.nl h)
    (small : ∀ j, j<cp.ns → Small6 (proj ep j))
    (u : Compiled f g h cp ep i v a s) (hm : m ≤ cp.ns)
    (ok : BranchAgg (rep 128 cp.nl) f g h cp ep i go m v) :
    ∃ z b t, Compiled f g h cp ep i z b t ∧ go z = true := by
  induction m generalizing v s a with
  | zero => exact ⟨v,a,s,u,ok⟩
  | succ m ih =>
    rcases agg_step ok with r|⟨j,l,w⟩
    · exact ih u (by omega) r
    have x := compile_more cf cg ch (small m hm) u hm j l
    exact ih x (by omega) w

theorem aggregated {go : Slots → Bool}
    (cf : Columns cp.nl f) (cg : Columns cp.nl g) (ch : Columns cp.nl h)
    (small : ∀ j, j<cp.ns → Small6 (proj ep j))
    (ok : agg4 (rep 128 cp.nl) f g h cp ep i go cp.ns nil4 = true) :
    ∃ z b t, Compiled f g h cp ep i z b t ∧ go z = true :=
  agg_aux cf cg ch small (init_compiled ..) le_rfl ok

end
end T31.One.Lane.Block
