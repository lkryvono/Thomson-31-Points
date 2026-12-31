module
public import T31.GuardTicket

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section
def nextStackG (o : ℕ) (f g h : Row) (cp : CP) (ep : EP) (m : ℕ) (v : Slots) :=
  grow v (makeWG o f g h (proj ep m) (projR cp m >>> 48))
    (selectK o (f 0) (atN (projR cp m) 24 0))

def BranchAggG (o : ℕ) (f g h : Row) (cp : CP) (ep : EP) (i : ℕ) (go : Slots → Bool)
    (m : ℕ) (v : Slots) :=
  aggG o f g h cp ep i go m v = true

theorem agg_stepG {o i m : ℕ} {f g h : Row} {cp : CP} {ep : EP} {v : Slots} {go : Slots → Bool}
    (ok : BranchAggG o f g h cp ep i go (m+1) v) :
    BranchAggG o f g h cp ep i go m v ∨
    (atN (projR cp m) 2 12 = i ∧ selectK o (f 0) (atN (projR cp m) 24 0) &&& v.used = 0 ∧
     BranchAggG o f g h cp ep i go m (nextStackG o f g h cp ep m v)) := by
  unfold BranchAggG at ok
  rw [aggG] at ok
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

def PartAtG (f g h : Row) (cp : CP) (ep : EP) (i r : ℕ) (w : Slots) :=
  ∃ t, t<cp.ns ∧ atN (projR cp t) 2 12 = i ∧ Slice f r 0 = atN (projR cp t) 24 0 ∧
      w = tabG f g h (proj ep t) (projR cp t >>> 48) r

def CompiledG (f g h : Row) (cp : CP) (ep : EP) (i : ℕ) (v : Slots) (b : Tests) (s : Matrix) :=
  Stack cp.nl v b s ∧ ∀ r, r<cp.nl → b r = true → PartAtG f g h cp ep i r (s r)
variable {f g h : Row} {cp : CP} {ep : EP} {i m : ℕ} {v : Slots} {s : Matrix} {a : Tests}

theorem init_compiledG (f g h : Row) (cp : CP) (ep : EP) (i : ℕ) :
    CompiledG f g h cp ep i nil4 never emptyM :=
  ⟨init_stack _,fun _ _ u => by cases u⟩

theorem compile_moreG (cf : Columns cp.nl f) (cg : Columns cp.nl g) (ch : Columns cp.nl h)
    (small : Small6 (proj ep m))
    (ok : CompiledG f g h cp ep i v a s) (hm : m < cp.ns) (j : atN (projR cp m) 2 12 = i)
    (safe : selectK (rep 128 cp.nl) (f 0) (atN (projR cp m) 24 0) &&& v.used = 0) :
    let b := selects f (atN (projR cp m) 24 0)
    let t := tabG f g h (proj ep m) (projR cp m >>> 48)
    CompiledG f g h cp ep i (nextStackG (rep 128 cp.nl) f g h cp ep m v) (combine a b) (insertM b s t) := by
  intro b t
  have x := select_column cf (lt_trans (fetch_lt (projR cp m) 24 0) (by decide : (2:ℕ)^24<2^25))
  rw [x,ok.1.used] at safe
  have d := empty_slots safe
  unfold nextStackG
  rw [x]
  refine ⟨more_stack ok.1 (ticketG cf cg ch small (projR cp m >>> 48)) d,?_⟩
  intro r hr hb
  cases k : b r
  · have u : a r = true := by simpa [combine,k] using hb
    simpa [insertM,k] using ok.2 _ hr u
  have eq : Slice f r 0 = atN (projR cp m) 24 0 := of_decide_eq_true k
  exact ⟨m,hm,j,eq,by simp [insertM,k,t]⟩

theorem agg_auxG {go : Slots → Bool}
    (cf : Columns cp.nl f) (cg : Columns cp.nl g) (ch : Columns cp.nl h)
    (small : ∀ j, j<cp.ns → Small6 (proj ep j))
    (u : CompiledG f g h cp ep i v a s) (hm : m ≤ cp.ns)
    (ok : BranchAggG (rep 128 cp.nl) f g h cp ep i go m v) :
    ∃ z b t, CompiledG f g h cp ep i z b t ∧ go z = true := by
  induction m generalizing v s a with
  | zero => exact ⟨v,a,s,u,ok⟩
  | succ m ih =>
    rcases agg_stepG ok with r|⟨j,l,w⟩
    · exact ih u (by omega) r
    have x := compile_moreG cf cg ch (small m hm) u hm j l
    exact ih x (by omega) w

theorem aggregatedG {go : Slots → Bool}
    (cf : Columns cp.nl f) (cg : Columns cp.nl g) (ch : Columns cp.nl h)
    (small : ∀ j, j<cp.ns → Small6 (proj ep j))
    (ok : aggG (rep 128 cp.nl) f g h cp ep i go cp.ns nil4 = true) :
    ∃ z b t, CompiledG f g h cp ep i z b t ∧ go z = true :=
  agg_auxG cf cg ch small (init_compiledG ..) le_rfl ok
def VerifiedG (cp : CP) (g : SGrid) (ep : EP) (p : TP) (d : Data) (n hdr : ℕ) :=
  ∃ (a b c : Slots) (u v w : Tests) (A B C : Matrix),
    CompiledG g.a g.c g.b cp ep 0 a u A ∧ CompiledG g.b g.a g.c cp ep 1 b v B ∧
    CompiledG g.c g.b g.a cp ep 2 c w C ∧ ThreeSlots cp g ep p d n hdr a b c

variable {cp : CP} {g : SGrid} {ep : EP} {p : TP} {d : Data} {n hdr : ℕ}
theorem aggs_paidG (ok : parallelG d n p cp ep hdr g = true) (u : Enough cp g)
    (s : ∀ j, j<cp.ns → Small6 (proj ep j)) : VerifiedG cp g ep p d n hdr := by
  unfold parallelG at ok
  have b := (Bool.and_eq_true_iff.mp ok).2
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x)),u.ones] at b
  obtain ⟨x,l,A,xs,b⟩ := aggregatedG u.a u.c u.b s b
  obtain ⟨y,m,B,ys,b⟩ := aggregatedG u.b u.a u.c s b
  obtain ⟨z,k,C,zs,b⟩ := aggregatedG u.c u.b u.a s b
  exact ⟨x,y,z,l,m,k,A,B,C,xs,ys,zs,b⟩

end
end T31.One.Lane.Block
