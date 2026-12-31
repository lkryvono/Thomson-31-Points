module
public import T31.Validate4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def nextStack (o : ℕ) (f g h : Row) (cp : CP) (ep : EP) (m : ℕ) (v : Slots) :=
  grow v (makeW o f g h (proj ep m) (projR cp m >>> 48))
    (selectK o (f 0) (atN (projR cp m) 24 0))

def BranchAgg (o : ℕ) (f g h : Row) (cp : CP) (ep : EP) (i : ℕ) (go : Slots → Bool)
    (m : ℕ) (v : Slots) :=
  agg4 o f g h cp ep i go m v = true

theorem agg_step {o i m : ℕ} {f g h : Row} {cp : CP} {ep : EP} {v : Slots} {go : Slots → Bool}
    (ok : BranchAgg o f g h cp ep i go (m+1) v) :
    BranchAgg o f g h cp ep i go m v ∨
    (atN (projR cp m) 2 12 = i ∧ selectK o (f 0) (atN (projR cp m) 24 0) &&& v.used = 0 ∧
     BranchAgg o f g h cp ep i go m (nextStack o f g h cp ep m v)) := by
  unfold BranchAgg at ok
  rw [agg4] at ok
  have t := unbind ok
  cases e : Nat.beq (atN (atN cp.ss 1544 m) 2 12) i
  · rw [e,Bool.cond_false] at t
    exact Or.inl t
  rw [e,Bool.cond_true] at t
  have u := unbind t
  obtain ⟨eq,a⟩ := Bool.and_eq_true_iff.mp u
  refine Or.inr ⟨Nat.eq_of_beq_eq_true e,Nat.eq_of_beq_eq_true eq,?_⟩
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at a
  dsimp only at a
  rw [slots_bind] at a
  exact a

def PartAt (f g h : Row) (cp : CP) (ep : EP) (i r : ℕ) (w : Slots) :=
  ∃ t, t<cp.ns ∧ atN (projR cp t) 2 12 = i ∧ Slice f r 0 = atN (projR cp t) 24 0 ∧
      w = tab f g h (proj ep t) (projR cp t >>> 48) r

def Compiled (f g h : Row) (cp : CP) (ep : EP) (i : ℕ) (v : Slots) (b : Tests) (s : Matrix) :=
  Stack cp.nl v b s ∧ ∀ r, r<cp.nl → b r = true → PartAt f g h cp ep i r (s r)

end
end T31.One.Lane.Block
